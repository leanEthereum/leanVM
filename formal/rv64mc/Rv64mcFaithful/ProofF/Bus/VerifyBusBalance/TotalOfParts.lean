/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalOfParts

  **`verify_bus_balance` meets `VerifyBusBalanceC` from its parts** (wave B2), over any program holding its
  template, on the image's allocator: every committed part theorem instantiated, and the parts proved apart or open
  taken as named goals (`GoalB26`, `GoalB33` to `GoalB36`, `GoalB37a`, `GoalB37b`), each in the shape its part theorem
  has: from its entry cut, given a continuation per exit, the run from its label.

  The run, part by part (map section 5):

  * B1 to B3 `front_grd` to `Grd` or `ErrOut`; B4 `errOut` from `ErrOut` to the return.
  * B2 `grd_alloc` to `Smp 0` or `Smp 1`; B5 to B7 to `Wts`; B8 `wts_gkr0` to `Gkr0` or `ErrG`.
  * B9 to B23 `gkr0_mem` to `Mem`, `ErrFree 0` or the four `ErrL` exits, each `ErrL` through `e2355`, `e2603`,
    `e2482`, `e2461` to `ErrG`; `ErrG` through `Vx.e1`, `Vx.e2` to `ErrFree 0`, and the six frees to the return
    (`errFree`).
  * B24 `b24g` to `Fin` or `ErrG2`; B25 `b25` to `Cl`; B26 (`GoalB26`) to `Bs` or `E57`, `E60`, `E62`; the claims'
    `Err` path `Vx.z57`, `Vx.z60`, `Vx.z62`, `Vx.z66`, `Vx.z78` to `ErrG2` (`errE57`).
  * B27 `b27` to `Bp`; B28 with B40's tail `Vx.b28_e62` to `Chkd` or `E62`; B31 `Vx.b31` to `SInv 0`.
  * B32 to B37, the side loop: `side_loop`, `side_step`, `blk_loop`, `blk_body` over `Vx.b32_step` and the goals.
  * B38 and B39 `sOut` from `SOut` to the return.

  Every stop is inside a part, into `V.hstop`: the composition adds no allocation, no stop and no growth. Each cut
  carries its own `HeapAt` budget (`spentTo`, `gkrP`, `layerSpent`), which every part proves at its exit from its
  entry's, so the charges summing to at most `vbbP l bc` is the parts' chain of budgets; `Vx.hstop` takes the stop
  where `Room env.alloc τ0 (vbbP l bc)` fails or `VerifyBusBalanceFail` holds.

  ## Main definitions

  * `At`, `Callees`, `EnvData`: the callees at their needs and the static data the template reads
  * `GoalB26`, `GoalB33`, `GoalB34`, `GoalB35`, `GoalB36`, `GoalB37a`, `GoalB37b`

  ## Main results

  * `errFree`, `errG2`, `errG`, `errE57`, `errE60`, `errE62`: the `Err` paths to the return
  * `vbb_run`: from the entry, given `Vx`
  * `total_of_parts`: `VerifyBusBalanceC` from the goals
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Front
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrOut
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Weights
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Samples
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Wts
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrLoop
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrTail
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrKids
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrKids61
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrMem
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailR
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrDrop
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrDrop57
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Bpoint
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrChEntry
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Recs
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR5
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkLoop
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.OkTail
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.OkCopy
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Layout
import Rv64mcFaithful.ProofF.Layout.FormEval.Defs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl d_c16_4cbbd8ca_words d_c96_2ea9ab91_words)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT RustAllocSpecT)
open Rv64mc.ProofF.Bus.BusLayout (BusLayoutC)
open Rv64mc.ProofF.Bus.TryMap (TryMapC)
open Rv64mc.ProofF.Bus.ClaimsFrom (ClaimsFromC)
open Rv64mc.ProofF.Bus.Claim (ClaimC)
open Rv64mc.ProofF.Bus.Framework (FrameworkC)
open Rv64mc.ProofF.Bus.FromElemForm (FromElemFormC)
open Rv64mc.ProofF.Bus.FromElemForms (FromElemFormsC)
open Rv64mc.ProofF.Bus.Selectors (SelectorsC)
open Rv64mc.ProofF.Bus.Shifted (ShiftedC)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateC)
open Rv64mc.ProofF.Drop.Bus (DropVecColumnClaimC DropSidesC DropBusLayoutC)
open Rv64mc.ProofF.Shared.Contracts (MultilinearEvalEC PolyEvalC EqKernelC DotC EMulC EPowC IndexMleC AddScaledC
  ClmulC ESumChainC)
open Rv64mc.ProofF.Layout.FormEval (FormEvalC)
open Rv64mc.ProofF.Bus.VerifyBusBalance.Blk (Sum side_loop side_step blk_loop blk_body)

/-! ## The callees and the static data -/

/-- **A callee's contract at a need within the frame's**: `C n` for some `n` with `0x5d0 + n ≤ need`. -/
def At (C : Nat → Prop) (need : Nat) : Prop := ∃ n, C n ∧ 0x5d0 + n ≤ need

/-- **The callees of `verify_bus_balance`**, each at its frozen contract (map section 7), those with a stack need
within the frame's. -/
structure Callees (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop where
  busLayout : At (BusLayoutC env p L.busLayout.idx) need
  grindCheck : At (GrindCheckC env p L.grindCheck.idx) need
  aff : AffSpecT env p L.allocateFirstFit.idx
  halt : HaltH env p L.halt.idx
  dealloc : At (DeallocSpecTC env p L.deallocate.idx) need
  duplex : At (DuplexC env p L.duplex.idx) need
  polyEval : At (PolyEvalC env p L.polyEval.idx) need
  rustAlloc : At (RustAllocSpecT env p L.rustAlloc.idx) need
  sumcheck : At (SumcheckC env p L.sumcheck.idx) need
  nextScalars : At (NextScalarsC env p L.nextScalars.idx) need
  multilinearEval : At (MultilinearEvalEC env p L.multilinearEvalE.idx) need
  concatVec : At (ConcatVecEC env p L.sliceVecE_AsConcatE_Concat.idx) need
  nextScalar : At (NextScalarC env p L.nextScalar.idx) need
  tryMap : At (TryMapC env p L.tryMapNeverShortCircuitCH2be087e3.idx) need
  claimsFrom : At (ClaimsFromC env p L.«from».idx) need
  claim : At (ClaimC env p L.closure0.idx) need
  indexMle : At (IndexMleC env p L.indexMle.idx) need
  dropClaims : At (DropVecColumnClaimC env p L.dropGlueVecColumnClaim.idx) need
  concatSlice : At (ConcatSliceEC env p L.sliceRefSliceE_AsConcatE_Concat.idx) need
  eqKernel : At (EqKernelC env p L.eqKernel.idx) need
  dot : At (DotC env p L.dot.idx) need
  mul : At (EMulC env p L.mul.idx) need
  evaluate : At (EvaluateC env p L.bytecode_Evaluate.idx) need
  growClaims : At (GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx) need
  pow : At (EPowC env p L.pow.idx) need
  framework : At (FrameworkC env p L.closure2.idx) need
  fromElemForm : At (FromElemFormC env p L.form_AsSpecFromElem_FromElemGlobal.idx) need
  fromElemForms : At (FromElemFormsC env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx) need
  selectors : At (SelectorsC env p L.asSpecFromIterNestedEMapH0a73a2e7_FromIter.idx) need
  shifted : At (ShiftedC env p L.asSpecFromIterNestedEMapHe708b3b5_FromIter.idx) need
  addScaled : At (AddScaledC env p L.addScaled.idx) need
  clmul : At (ClmulC env p L.clmul.idx) need
  formEval : At (FormEvalC env p L.form_Evaluate.idx) need
  sumChain : At (ESumChainC env p L.sumChainIntoIterEIntoIterE.idx) need
  growTotals : At (GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx) need
  dropSides : At (DropSidesC env p L.dropGlueEnumerateIntoIteHf1b15719.idx) need
  memcpy : At (MemcpyGH env p L.memcpy.idx) need
  dropLayout : At (DropBusLayoutC env p L.dropGlueBusLayout.idx) need
  sliceIndexFail : AbortsH env p L.sliceIndexFail.idx 0
  panicFmt : AbortsH env p L.panicFmt.idx 0
  panicBoundsCheck : AbortsH env p L.panicBoundsCheck.idx 0

/-- **The static data the template reads beyond `Vx`'s**: `vec![None; n]`'s bound (651), `clmul`'s class mask
(the products' masks, 974), the count side's weights `[1]` (B31), and the zero block `d_c96_2ea9ab91` that B26's
`sumcheck` reads, its end below the stack limit (`d96`, `d96_nb`). -/
structure EnvData (env : EnvH) (L : Link) : Prop where
  d5 : (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data
  d8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data
  d16 : DataWords env L.d_c16_4cbbd8ca.addr d_c16_4cbbd8ca_words
  d96 : DataWords env L.d_c96_2ea9ab91.addr d_c96_2ea9ab91_words
  d96_nb : L.d_c96_2ea9ab91.addr.toNat + 96 ≤ env.stackLimit.toNat

/-! ## The parts proved apart or open, as goals

Each goal holds over every entry (`Vx`), with the callees and the static data. An exit's continuation takes every
ghost argument of its cut that the parts after it accept, so a part theorem fixing some of them instantiates the
goal by specializing its continuations. -/

/-- **Part B26** (labels 2293 to 2354, and B40's 3523 to 3537): from `Cl` (2293) to `Bs` (2403) or to the claims'
`Err` cuts `E57` (2357), `E60` (2360), `E62` (2362). -/
def GoalB26 : Prop :=
  ∀ ⦃env : EnvH⦄ ⦃p : Lprog (Op Reg) Reg⦄ ⦃i : Nat⦄ ⦃L : Link⦄ ⦃need : Nat⦄ ⦃Q : State rvIsa → Prop⦄
    ⦃ret top : Word⦄ ⦃rest : List Frame⦄ ⦃l : Model.LayoutRust⦄ ⦃bc : Model.BytecodeRust⦄ ⦃t : Model.TState⦄
    ⦃bs bl bbs live0 : List Hole⦄ ⦃τ0 : Nat⦄ ⦃R0 : Reg → Word⦄ ⦃m0 : MachineState⦄,
    Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 → Callees env p L need → EnvData env L →
    ∀ live regs m bL wb bp bm bk M tf, Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf →
    (∀ live' regs' m' bL' wb' bp' bm' bk' B tb,
      Bs env l t bs live0 R0 m0 τ0 live' regs' m' bc bL' wb' bp' bm' bk' B tb →
      Run p i Q ret top rest m0 4806 regs' m') →
    (∀ live' regs' m' bL' wb' w', E57 env l t live0 R0 m0 τ0 live' regs' m' bc bL' wb' w' →
      Run p i Q ret top rest m0 4714 regs' m') →
    (∀ live' regs' m' bL' wb' w', E60 env l t live0 R0 m0 τ0 live' regs' m' bc bL' wb' w' →
      Run p i Q ret top rest m0 4720 regs' m') →
    (∀ live' regs' m' bL' wb' w', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL' wb' w' →
      Run p i Q ret top rest m0 4724 regs' m') →
    Run p i Q ret top rest m0 4586 regs m

/-- **Part B33** (labels 2930 to 3013, first entry 2885), `blk_body`'s premise `b33`: from `BInv j` to `AsForm`. -/
def GoalB33 : Prop :=
  ∀ ⦃env : EnvH⦄ ⦃p : Lprog (Op Reg) Reg⦄ ⦃i : Nat⦄ ⦃L : Link⦄ ⦃need : Nat⦄ ⦃Q : State rvIsa → Prop⦄
    ⦃ret top : Word⦄ ⦃rest : List Frame⦄ ⦃l : Model.LayoutRust⦄ ⦃bc : Model.BytecodeRust⦄ ⦃t : Model.TState⦄
    ⦃bs bl bbs live0 : List Hole⦄ ⦃τ0 : Nat⦄ ⦃R0 : Reg → Word⦄ ⦃m0 : MachineState⦄,
    Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 → Callees env p L need → EnvData env L →
    ∀ (bL wb bp bm bk bb : List Hole) (B : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (bfs : List (List Hole))
      (bt : List Hole) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals),
    ∀ j live regs m bfm fj pr, BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0
      fp1 k fs ts S j fj pr →
      (∀ live' regs' m' bfm' bfb b, AsForm env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt
        bfb B tb fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6028 regs' m') →
      Run p i Q ret top rest m0 5860 regs m

/-- **Part B34** (labels 3014 to 3155), `blk_body`'s premise `b34`: from `AsForm` to `Pw`. -/
def GoalB34 : Prop :=
  ∀ ⦃env : EnvH⦄ ⦃p : Lprog (Op Reg) Reg⦄ ⦃i : Nat⦄ ⦃L : Link⦄ ⦃need : Nat⦄ ⦃Q : State rvIsa → Prop⦄
    ⦃ret top : Word⦄ ⦃rest : List Frame⦄ ⦃l : Model.LayoutRust⦄ ⦃bc : Model.BytecodeRust⦄ ⦃t : Model.TState⦄
    ⦃bs bl bbs live0 : List Hole⦄ ⦃τ0 : Nat⦄ ⦃R0 : Reg → Word⦄ ⦃m0 : MachineState⦄,
    Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 → Callees env p L need → EnvData env L →
    ∀ (bL wb bp bm bk bb : List Hole) (B : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (bfs : List (List Hole))
      (bt : List Hole) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals),
    ∀ j live regs m bfm bfb b fj pr, AsForm env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb
      B tb fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m' bfm', Pw env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt bfb B tb
        fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6312 regs' m') →
      Run p i Q ret top rest m0 6028 regs m

/-- **Part B35** (labels 3156 to 3252), `blk_body`'s premise `b35`: from `Pw` to `EvCall`. -/
def GoalB35 : Prop :=
  ∀ ⦃env : EnvH⦄ ⦃p : Lprog (Op Reg) Reg⦄ ⦃i : Nat⦄ ⦃L : Link⦄ ⦃need : Nat⦄ ⦃Q : State rvIsa → Prop⦄
    ⦃ret top : Word⦄ ⦃rest : List Frame⦄ ⦃l : Model.LayoutRust⦄ ⦃bc : Model.BytecodeRust⦄ ⦃t : Model.TState⦄
    ⦃bs bl bbs live0 : List Hole⦄ ⦃τ0 : Nat⦄ ⦃R0 : Reg → Word⦄ ⦃m0 : MachineState⦄,
    Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 → Callees env p L need → EnvData env L →
    ∀ (bL wb bp bm bk bb : List Hole) (B : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (bfs : List (List Hole))
      (bt : List Hole) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals),
    ∀ j live regs m bfm bfb b fj pr, Pw env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb
      fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m', EvCall env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0
        fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6506 regs' m') →
      Run p i Q ret top rest m0 6312 regs m

/-- **Part B36** (labels 3253 to 3312, then 2886 to 2929), `blk_body`'s premise `b36`: from `EvCall` to
`BInv (j + 1)` or `BOut`. -/
def GoalB36 : Prop :=
  ∀ ⦃env : EnvH⦄ ⦃p : Lprog (Op Reg) Reg⦄ ⦃i : Nat⦄ ⦃L : Link⦄ ⦃need : Nat⦄ ⦃Q : State rvIsa → Prop⦄
    ⦃ret top : Word⦄ ⦃rest : List Frame⦄ ⦃l : Model.LayoutRust⦄ ⦃bc : Model.BytecodeRust⦄ ⦃t : Model.TState⦄
    ⦃bs bl bbs live0 : List Hole⦄ ⦃τ0 : Nat⦄ ⦃R0 : Reg → Word⦄ ⦃m0 : MachineState⦄,
    Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 → Callees env p L need → EnvData env L →
    ∀ (bL wb bp bm bk bb : List Hole) (B : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (bfs : List (List Hole))
      (bt : List Hole) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals),
    ∀ j live regs m bfm bfb b fj pr, EvCall env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B
      tb fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m' bfm' fj' pr', BInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt B
        tb fp0 fp1 k fs ts S (j + 1) fj' pr' → Run p i Q ret top rest m0 5860 regs' m') →
      (∀ live' regs' m' bfm' fn pr', BOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt B
        tb fp0 fp1 k fs ts S fn pr' → Run p i Q ret top rest m0 6626 regs' m') →
      Run p i Q ret top rest m0 6506 regs m

/-- **Part B37, its first run** (labels 3313 to 3319), `side_step`'s premise `b37a`: from `BOut` to `Sum`. -/
def GoalB37a : Prop :=
  ∀ ⦃env : EnvH⦄ ⦃p : Lprog (Op Reg) Reg⦄ ⦃i : Nat⦄ ⦃L : Link⦄ ⦃need : Nat⦄ ⦃Q : State rvIsa → Prop⦄
    ⦃ret top : Word⦄ ⦃rest : List Frame⦄ ⦃l : Model.LayoutRust⦄ ⦃bc : Model.BytecodeRust⦄ ⦃t : Model.TState⦄
    ⦃bs bl bbs live0 : List Hole⦄ ⦃τ0 : Nat⦄ ⦃R0 : Reg → Word⦄ ⦃m0 : MachineState⦄,
    Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 → Callees env p L need → EnvData env L →
    ∀ (bL wb bp bm bk bb : List Hole) (B : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat)
      (fs : List (List Form)) (ts : List E),
    ∀ live regs m bfs bfm bt S fn pr, BOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts S fn pr →
      (∀ live' regs' m', Sum env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k
        fs ts S fn pr → Run p i Q ret top rest m0 6640 regs' m') →
      Run p i Q ret top rest m0 6626 regs m

/-- **Part B37, its second run** (labels 3320 to 3394), `side_step`'s premise `b37b`: from `Sum` to `SInv (k + 1)`
(through 3376 or 3386 to 2794) or `SOut`. -/
def GoalB37b : Prop :=
  ∀ ⦃env : EnvH⦄ ⦃p : Lprog (Op Reg) Reg⦄ ⦃i : Nat⦄ ⦃L : Link⦄ ⦃need : Nat⦄ ⦃Q : State rvIsa → Prop⦄
    ⦃ret top : Word⦄ ⦃rest : List Frame⦄ ⦃l : Model.LayoutRust⦄ ⦃bc : Model.BytecodeRust⦄ ⦃t : Model.TState⦄
    ⦃bs bl bbs live0 : List Hole⦄ ⦃τ0 : Nat⦄ ⦃R0 : Reg → Word⦄ ⦃m0 : MachineState⦄,
    Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 → Callees env p L need → EnvData env L →
    ∀ (bL wb bp bm bk bb : List Hole) (B : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat)
      (fs : List (List Form)) (ts : List E),
    ∀ live regs m bfs bfm bt S fn pr, Sum env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts S fn pr →
      (∀ live' regs' m' bfs' bfm' bt' fs' ts', SInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs'
        bfm' bt' B tb fp0 fp1 (k + 1) fs' ts' → Run p i Q ret top rest m0 5594 regs' m') →
      (∀ live' regs' m' bfm' bt' fs' ts', SOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfm' bt' B
        tb fp0 fp1 fs' ts' → Run p i Q ret top rest m0 6790 regs' m') →
      Run p i Q ret top rest m0 6640 regs m

/-! ## The `Err` paths -/

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`ErrFree 0` (label 188) to the return**: the six placement buffers freed (`free0` to `free5`), the epilogue. -/
theorem errFree (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m 0) : Run p i Q ret top rest m0 376 regs m :=
  free0 V hDe hnD h fun _ _ _ h1 => free1 V hDe hnD h1 fun _ _ _ h2 => free2 V hDe hnD h2 fun _ _ _ h3 =>
    free3 V hDe hnD h3 fun _ _ _ h4 => free4 V hDe hnD h4 fun _ _ _ h5 => free5 V hDe hnD h5 fun _ _ _ h6 =>
    epilogue V h6.toRet

/-- **`ErrG2` (label 2083) to the return**, through `Vx.e2`. -/
theorem errG2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : ErrG2 env l t live0 R0 m0 τ0 live regs m bc bL wb w) : Run p i Q ret top rest m0 4166 regs m :=
  V.e2 hDe hnD h fun _ _ _ h0 => errFree V hDe hnD h0

/-- **`ErrG` (label 2078) to the return**, through `Vx.e1`. -/
theorem errG (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : ErrG env l t live0 R0 m0 τ0 live regs m bc bL wb w) : Run p i Q ret top rest m0 4156 regs m :=
  V.e1 h fun _ _ h2 => errG2 V hDe hnD h2

/-- **`E62` (label 2362) to the return**: the claims dropped, `memory` and the GKR's vectors freed. -/
theorem errE62 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC nD : Nat}
    (hDC : DropVecColumnClaimC env p L.dropGlueVecColumnClaim.idx nC) (hnC : 0x5d0 + nC ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : E62 env l t live0 R0 m0 τ0 live regs m bc bL wb w) : Run p i Q ret top rest m0 4724 regs m :=
  V.z62 hDC hnC h fun _ _ _ h66 => V.z66 hDe hnD h66 fun _ _ _ h78 => V.z78 hDe hnD h78 fun _ _ _ h2 =>
    errG2 V hDe hnD h2

/-- **`E60` (label 2360) to the return**, through `Vx.z60`. -/
theorem errE60 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC nD : Nat}
    (hDC : DropVecColumnClaimC env p L.dropGlueVecColumnClaim.idx nC) (hnC : 0x5d0 + nC ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : E60 env l t live0 R0 m0 τ0 live regs m bc bL wb w) : Run p i Q ret top rest m0 4720 regs m :=
  V.z60 h fun _ h62 => errE62 V hDC hnC hDe hnD h62

/-- **`E57` (label 2357) to the return**, through `Vx.z57`. -/
theorem errE57 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC nD : Nat}
    (hDC : DropVecColumnClaimC env p L.dropGlueVecColumnClaim.idx nC) (hnC : 0x5d0 + nC ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : E57 env l t live0 R0 m0 τ0 live regs m bc bL wb w) : Run p i Q ret top rest m0 4714 regs m :=
  V.z57 h fun _ _ h60 => errE60 V hDC hnC hDe hnD h60

/-! ## The composition -/

/-- **From the entry**, given `Vx`, the callees, the static data and the goals: each part in turn, each exit into
the part at its label. -/
theorem vbb_run (gB26 : GoalB26) (gB33 : GoalB33) (gB34 : GoalB34) (gB35 : GoalB35) (gB36 : GoalB36)
    (gB37a : GoalB37a) (gB37b : GoalB37b) (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hC : Callees env p L need) (hE : EnvData env L) : Run p i Q ret top rest m0 0 R0 m0 := by
  obtain ⟨_, hB, hnB⟩ := hC.busLayout
  obtain ⟨_, hG, hnG⟩ := hC.grindCheck
  obtain ⟨_, hDe, hnDe⟩ := hC.dealloc
  obtain ⟨_, hDu, hnDu⟩ := hC.duplex
  obtain ⟨_, hPE, hnPE⟩ := hC.polyEval
  obtain ⟨_, hRA, hnRA⟩ := hC.rustAlloc
  obtain ⟨_, hSC, hnSC⟩ := hC.sumcheck
  obtain ⟨_, hNS, hnNS⟩ := hC.nextScalars
  obtain ⟨_, hMl, hnMl⟩ := hC.multilinearEval
  obtain ⟨_, hCV, hnCV⟩ := hC.concatVec
  obtain ⟨_, hN1, hnN1⟩ := hC.nextScalar
  obtain ⟨_, hTM, hnTM⟩ := hC.tryMap
  obtain ⟨_, hCF, hnCF⟩ := hC.claimsFrom
  obtain ⟨_, hCl, hnCl⟩ := hC.claim
  obtain ⟨_, hDC, hnDC⟩ := hC.dropClaims
  obtain ⟨_, hCS, hnCS⟩ := hC.concatSlice
  obtain ⟨_, hEK, hnEK⟩ := hC.eqKernel
  obtain ⟨_, hDt, hnDt⟩ := hC.dot
  obtain ⟨_, hMu, hnMu⟩ := hC.mul
  obtain ⟨_, hEv, hnEv⟩ := hC.evaluate
  obtain ⟨_, hGC, hnGC⟩ := hC.growClaims
  obtain ⟨_, hPw, hnPw⟩ := hC.pow
  obtain ⟨_, hFw, hnFw⟩ := hC.framework
  obtain ⟨_, hFE, hnFE⟩ := hC.fromElemForm
  obtain ⟨_, hFEs, hnFEs⟩ := hC.fromElemForms
  obtain ⟨_, hSel, hnSel⟩ := hC.selectors
  obtain ⟨_, hSh, hnSh⟩ := hC.shifted
  obtain ⟨_, hDS, hnDS⟩ := hC.dropSides
  obtain ⟨_, hMc, hnMc⟩ := hC.memcpy
  obtain ⟨_, hDB, hnDB⟩ := hC.dropLayout
  -- B38, B39: `SOut` to the return
  have kOut : ∀ bL wb bp bm bk bb B tb fp0 fp1 live regs m bfm bt fs ts, SOut env l t bs live0 R0 m0 τ0 live regs m
      bc bL wb bp bm bk bb bfm bt B tb fp0 fp1 fs ts → Run p i Q ret top rest m0 6790 regs m :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => sOut V hDS hnDS hMc hnMc hDe hnDe hDB hnDB h
  -- B32 to B37: the side loop from `SInv k` to `SOut`
  have kSide : ∀ bL wb bp bm bk bb B tb fp0 fp1 k live regs m bfs bfm bt fs ts, SInv env l t bs live0 R0 m0 τ0 live
      regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts → Run p i Q ret top rest m0 5594 regs m :=
    fun bL wb bp bm bk bb B tb fp0 fp1 =>
      side_loop (fun k _ _ _ _ _ _ fs ts h kN kO =>
        side_step (Blk.Vx.b32_step V hSel hnSel hSh hnSh hDt hnDt)
          (fun bfs bt S _ _ _ bfm h0 kB =>
            blk_loop (blk_body (gB33 V hC hE bL wb bp bm bk bb B tb fp0 fp1 bfs bt k fs ts S)
                (gB34 V hC hE bL wb bp bm bk bb B tb fp0 fp1 bfs bt k fs ts S)
                (gB35 V hC hE bL wb bp bm bk bb B tb fp0 fp1 bfs bt k fs ts S)
                (gB36 V hC hE bL wb bp bm bk bb B tb fp0 fp1 bfs bt k fs ts S))
              kB 0 _ _ _ bfm fs 0 h0)
          (gB37a V hC hE bL wb bp bm bk bb B tb fp0 fp1 k fs ts)
          (gB37b V hC hE bL wb bp bm bk bb B tb fp0 fp1 k fs ts) h kN kO)
        (kOut bL wb bp bm bk bb B tb fp0 fp1)
  -- B27, B28, B31: `Bs` to `SInv 0`, or `E62`
  have kBs : ∀ live regs m bL wb bp bm bk B tb, Bs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk B tb →
      Run p i Q ret top rest m0 4806 regs m :=
    fun _ _ _ _ _ _ _ _ _ _ h => b27 V hCS hnCS h fun _ _ _ _ hp =>
      V.b28_e62 hEK hnEK hDt hnDt hMu hnMu hDe hnDe hEv hnEv hp
        (fun _ _ _ hc => B31.Vx.b31 V hPw hnPw hFw hnFw hFE hnFE hFEs hnFEs hE.d16 hc
          fun _ _ _ _ _ _ _ _ hs => kSide _ _ _ _ _ _ _ _ _ _ 0 _ _ _ _ _ _ _ _ hs)
        fun _ _ _ he => errE62 V hDC hnDC hDe hnDe he
  -- B24 to B26: `Mem` to `Bs`, or an `Err`
  have kMem : ∀ live regs m bL wb bp w b ct pt tv tm, Mem env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct
      pt tv tm → Run p i Q ret top rest m0 4242 regs m :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => b24g V hNS hnNS hDu hnDu hN1 hnN1 hDe hnDe h
      (fun _ _ _ _ _ _ _ _ hf => b25 V hTM hnTM hCF hnCF hCl hnCl hGC hnGC hf fun _ _ _ _ hc =>
        gB26 V hC hE _ _ _ _ _ _ _ _ _ _ hc (fun _ _ _ _ _ _ _ _ _ _ h => kBs _ _ _ _ _ _ _ _ _ _ h)
          (fun _ _ _ _ _ _ h => errE57 V hDC hnDC hDe hnDe h) (fun _ _ _ _ _ _ h => errE60 V hDC hnDC hDe hnDe h)
          fun _ _ _ _ _ _ h => errE62 V hDC hnDC hDe hnDe h)
      fun _ _ _ h => errG2 V hDe hnDe h
  -- B1 to B23: the entry to `Mem`, or an `Err`
  refine front_grd V hB hnB hG hnG (fun _ _ _ _ _ h => ?_) fun _ _ _ _ h => errOut V hDe hnDe h
  refine grd_alloc V hC.aff hC.halt h (fun _ _ _ _ h0 => smp_b5_0 V hDu hnDu h0 fun _ _ _ _ h7 => ?_)
    fun _ _ _ _ _ h1 => smp_b5_1 V hDu hnDu h1 fun _ _ _ _ h7 => ?_
  all_goals
    refine smp_b6 V hDu hnDu h7 fun _ _ _ _ h13 => smp_b7 V hDu hnDu h13 fun _ _ _ _ _ _ hw =>
      wts_gkr0 V hnDu hw (fun _ _ _ _ _ hg => ?_) fun _ _ he => errG V hDe hnDe he
    exact gkr0_mem V hC.aff hC.halt hE.d5 hDu hnDu hPE hnPE hRA hnRA hSC hnSC hNS hnNS hDe hnDe hMl hnMl hCV hnCV
      hE.d8 hg (fun _ _ _ _ _ _ _ hm => kMem _ _ _ _ _ _ _ _ _ _ _ _ hm) (fun _ _ _ h => errFree V hDe hnDe h)
      (fun _ _ _ h => e2355 V hDe hnDe h fun _ _ _ he => errG V hDe hnDe he)
      (fun _ _ _ h => e2603 V hDe hnDe h fun _ _ _ he => errG V hDe hnDe he)
      (fun _ _ _ h => e2482 V hDe hnDe h fun _ _ _ he => errG V hDe hnDe he)
      fun _ _ _ h => e2461 V hDe hnDe h fun _ _ _ he => errG V hDe hnDe he

/-- **`verify_bus_balance` meets `VerifyBusBalanceC`** from its parts: the goals of the parts proved apart or open,
over any program holding its template, the callees at their needs, the static data, on the image's allocator. -/
theorem total_of_parts (gB26 : GoalB26) (gB33 : GoalB33) (gB34 : GoalB34) (gB35 : GoalB35) (gB36 : GoalB36)
    (gB37a : GoalB37a) (gB37b : GoalB37b) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hC : Callees env p L need)
    (hE : EnvData env L) : VerifyBusBalanceC env p i need := by
  rintro l bc t bs bl bbs live own τ Q ret top rest regs m ⟨⟨⟨hx1, hx2⟩, hstk, hst, ⟨hP, hH⟩, h16⟩, hW⟩ hstop hk
  obtain rfl := hP.1
  have hn : 0x5d0 ≤ need := by obtain ⟨_, -, h⟩ := hC.busLayout; omega
  exact vbb_run gB26 gB33 gB34 gB35 gB36 gB37a gB37b
    ⟨hp, hL, hae, hD, hx1, hx2, hstk, hn, h16, hW, hst, hP, hH, hk, hstop⟩ hC hE rfl

end Rv64mc.ProofF.Bus.VerifyBusBalance

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_run

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.total_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.total_of_parts
