/-
  Rv64mcFaithful.ProofF.Walk.Parts

  **The parts of `walk`'s proof as statements** (C1's discipline: each a `def G… : Prop`, proved later as a theorem
  of that type), between the frozen cuts of `Walk/Cut.lean`, and **`TotalOfPartsGoal`**: `WalkC` from them. Each goal
  is in the continuation form of `Layout/BuildLayout/Parts.lean`: from its cut, given that every cut it reaches is
  total, its own label is total. Label `N` of the template is instruction `2 N` of its body (`At V (2 N)`).

  **The stop.** `WalkC` is a `ContractXTH`: a run stops (`a0 = 2`) only without `Room` for `walkP` above the entry's
  top or where `walkFail` holds. That one stop (`Stops`) is in `Ok`, so every part discharges its stop sites into it:
  an own allocation's or a callee's `HeapStop` through the cut's budget (`Cut.budget_own`, `Cut.budget_call`), a
  callee's `Fail` or a Rust-only panic as the `walkFail` disjunct at the Model state the cut's run equalities name.

  **The cuts' Model values.** A cut after a call fixes only the values of the steps it has passed (`Cut.V`), so each
  continuation into the next stage quantifies over all `v`; inside a loop (the tables', the values', the public
  claims') the values are fixed, and the heads are indexed by `v` and the loop's counters. The composition is by
  downward induction on the counters (`Layout.BuildLayout.down`).

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `G1` | entry (0) | `C1` (151) |
  | `G2` | `C1` (151) | `C2` (215), `E522`, `E511`, `E501` |
  | `G3` | `C2` (215) | `C3` (301), `E501`, `E498`, `E488`, `E477` |
  | `G4` | `C3` (301) | `C4` (432) |
  | `G5` | `C4` (432) | `C5` (586), `E437` |
  | `G6` | `C5` (586) | `C6` at table 0 (639), `E437` |
  | `GC6` | `C6` at table `t` (639) | `C7` at value 0 (662), `C6` at `t + 1`, `CT` (709) |
  | `GC7` | `C7` at value `j` (662) | `C7` at `j + 1`, `C6` at `t + 1`, `CT` |
  | `GT` | `CT` (709) | `C8` at claim 0 (756), `E1079` |
  | `GC8` | `C8` at claim `n` (756) | `C8` at `n + 1`, `C8x` (840), `E1068` |
  | `G9` | `C8x` (840) | `C9` (908), `E1068` |
  | `G10` | `C9` (908) | `C10` (998), `E1053` |
  | `G11` | `C10` (998) | `COk` (1197), `E1068` (through 1059) |
  | `GOk` | `COk` (1197) | the return (`Rets`, through the epilogue 522 to 536) |
  | `GE1053` | `E1053` | `E1068` |
  | `GE1068` | `E1068` | `E1079` |
  | `GE1079` | `E1079` | `E479`, `E488` |
  | `GE437` | `E437` | `E477` |
  | `GE477`, `GE479` | `E477`, `E479` | `E488` |
  | `GE488` | `E488` | `E498` |
  | `GE498` | `E498` | `E501` |
  | `GE501` | `E501` | `E511`, `E522` |
  | `GE511` | `E511` | `E522` |
  | `GE522` | `E522` | the return (`Rets`, the `Err` arm) |

  ## Main definitions

  * `Ent`, `Ent.on`, `At`, `From`, `Stops`, `Rets`, `lay`, `Fx`, `Callees`, `Ok`, `nv`
  * the heads `K1` to `K10`, `KT`, `K8x`, `KOk`, `KE522` to `KE1079`
  * the goals `G1` to `G11`, `GC6`, `GC7`, `GT`, `GC8`, `GOk`, `GE1053` to `GE522`

  ## Main results

  * `fx_of_pre`: `Fx` from the entry's precondition
  * `total_of_parts`: `TotalOfPartsGoal`
-/

import Rv64mcFaithful.ProofF.Walk.Cut
import Rv64mcFaithful.ProofF.Walk.Helpers.Defs
import Rv64mcFaithful.ProofF.Layout.BuildLayout.Parts
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Whir
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime
import Rv64mcFaithful.ProofF.Shared.Contracts.Layout
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalK.Defs
import Rv64mcFaithful.ProofF.Drop.DropGlueBusDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueLayoutDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueVecPairsDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaimsDefs
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Alloc.Hyps
import Rv64mc.GenF.Tmpl.Verifier.Walk
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Compile
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (DoReserveSpecT GrowOneSpecT)
open Rv64mc.ProofF.Bus.VerifyBusBalance (VerifyBusBalanceC)
open Rv64mc.ProofF.Bus.TableSumcheck (TableSumcheckC)
open Rv64mc.ProofF.Keccak.VerifyKeccak (VerifyKeccakC)
open Rv64mc.ProofF.Whir.StackedOpening (VsoC)
open Rv64mc.ProofF.Multilinear.MultilinearEvalK (MultilinearEvalKC)
open Rv64mc.ProofF.Drop.Bus (DropVecColumnClaimC)
open Rv64mc.ProofF.Drop.VecVecForm (DropSpecT DropLayoutSpecT)
open Rv64mc.ProofF.Drop.VecPairs (VecPairsDropC)
open Rv64mc.ProofF.Drop.StackClaims (StackClaimsDropC)
open Rv64mc.ProofF.Walk.Helpers (ZipNextC FoldTablesC)
open Rv64mc.ProofF.Walk.Cut (C1 C2 C3 C4 C5 C6 C7 CT C8 C8x C9 C10 COk E522 E511 E501 E498 E488 E477 E479 E437
  E1079 E1068 E1053 Bk Saved)
open Rv64mc.ProofF.Layout.BuildLayout (down)
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

/-! ## The entry, the states, the continuations -/

/-- **The call's entry**: `Layout.Frame.Ent` (its `sp` the frame's base, `top - 0x620`) and the bytecode, the
public input, the proof and their blocks the contract quantifies over. -/
structure Ent extends Layout.Frame.Ent where
  bc : Model.BytecodeRust
  pi : List (BitVec 8)
  pf : Proof
  bbs : List Hole
  pbs : List Hole

/-- A cut of `Cut.lean` at `V`'s entry: its arguments up to the live set. -/
abbrev Ent.on {α : Type} (V : Ent)
    (C : EnvH → Model.BytecodeRust → List (BitVec 8) → Proof → List Hole → List Hole → List Hole →
      (Reg → Word) → MachineState → Nat → α) : α :=
  C V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ

/-- **The state at instruction `pc` of `walk`.** -/
abbrev At (V : Ent) (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop := Layout.Frame.At V.toEnt pc r M

/-- **Every state at the cut `C`, with any live set, is total from `pc`.** -/
def From (V : Ent) (C : List Hole → (Reg → Word) → MachineState → Prop) (pc : Nat) : Prop :=
  ∀ lv r M, C lv r M → At V pc r M

/-- **The stop continuation** `WalkC` gives, its exact stop: `a0 = 2` without `Room` for `walkP` above the entry's
top, or where `walkFail` holds. -/
def Stops (V : Ent) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room V.env.alloc V.τ (walkP V.bc V.pi V.pf) ∨ walkFail V.bc V.pi V.pf) →
    rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `WalkC` gives: `WalkPost` under `HeapPost` at drift `walkD`, the frame `HeapW`. -/
def Rets (V : Ent) : Prop :=
  ∀ r' m', HoldsTH.post V.env
      (fun regs m r' m' => HeapPost V.env.alloc V.live [] V.τ (walkD V.bc V.pi V.pf)
        (WalkPost V.env V.bc V.pi V.pf V.live [] V.τ regs m r' m') m')
      (HeapW V.env V.live [] WalkOut) V.ret V.top V.R0 V.m0 r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩

/-- **`walk`'s frame** for the kit (`Layout.Frame.Lay`): `0x620` bytes, the scratch slots below the callee-saved area
(`0x5b8`), the frame invariant the saves (`Cut.Saved`), none on registers. -/
abbrev lay : Layout.Frame.Lay := ⟨0x620, 0, 0x5b8, fun _ R0 M => Saved R0 M, fun _ _ => True⟩

/-- **The run's fixed facts**: the frame (`Layout.Frame.Ctx` over `lay`, the template at `V.i`), the link, the image's
allocator's static (`ALLOCATOR`, loaded at 172 and, as `ALLOCATOR_1`, at 512), the stack need, `sp = top - 0x620`,
the precondition. `walk` reads no other static data: its panics' locations are only passed on. -/
structure Fx (V : Ent) (L : Link) (need : Nat) : Prop where
  ctx : Layout.Frame.Ctx lay V.toEnt need (tmpl L)
  hL : L.WF V.p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hA1 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64
  needLe : GenF.Needs.Verifier.Walk ≤ need
  hsp : V.sp = V.top + 0xfffffffffffff9e0#64
  r0sp : V.R0 .x2 = V.top
  pre : WalkPre V.env V.bc V.pi V.pf V.bbs V.pbs V.live [] V.τ V.R0 V.m0

/-- **The frozen callees' contracts** (`maps/walk.md` section 7), each at a stack need that fits below the frame
(`0x620` bytes) within `need`: the allocator (`allocate_first_fit`, `deallocate`, `do_reserve_and_handle`, the two
`grow_one`s), `memcpy`, `memset`, `keccak_f` (the inlined `Transcript::new`), `next_scalars`, `build_layout`,
`read_ood`, `verify_bus_balance`, the tables' fold (closure 2), `grind_check`, `sample`, `powers`, `dot`,
`table_sumcheck`, `from_elem`, the public claims' `Zip::next`, `Vec<E>::clone`, `multilinear_eval::<K>`,
`verify_keccak`, `ring_switch`, `Box::new_uninit`, `extend_desugared`, `verify_stacked_opening`, the drops of the
`Err` ladder and the end (`Vec<ColumnClaim>`, `Vec<Vec<Form>>`, `Layout`, `RingWeight`, the evaluations, the stack
claims), the panics and `halt`. -/
structure Callees (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop where
  aff : AffSpecT env p L.allocateFirstFit.idx
  dealloc : ∃ n, DeallocSpecTC env p L.deallocate.idx n ∧ 0x620 + n ≤ need
  reserve : ∃ n, DoReserveSpecT env p L.doReserveAndHandleGlobal.idx n ∧ 0x620 + n ≤ need
  growCC : ∃ n, GrowOneSpecT env 8 GenF.Layouts.ColumnClaim.byteSize p L.rawVecColumnClaim_GrowOne.idx n ∧
    0x620 + n ≤ need
  growGC : ∃ n, GrowOneSpecT env 8 GenF.Layouts.StackClaim.byteSize p L.rawVecGluedClaim_GrowOne.idx n ∧
    0x620 + n ≤ need
  memcpy : ∃ n, MemcpyGH env p L.memcpy.idx n ∧ 0x620 + n ≤ need
  memset : ∃ n, MemsetGH env p L.memset.idx n ∧ 0x620 + n ≤ need
  keccakF : ∃ n, KeccakFC env p L.keccakF.idx n ∧ 0x620 + n ≤ need
  nextScalars : ∃ n, NextScalarsC env p L.nextScalars.idx n ∧ 0x620 + n ≤ need
  buildLayout : ∃ n, BuildLayoutC env p L.buildLayout.idx n ∧ 0x620 + n ≤ need
  readOod : ∃ n, ReadOodC env p L.readOod.idx n ∧ 0x620 + n ≤ need
  vbb : ∃ n, VerifyBusBalanceC env p L.verifyBusBalance.idx n ∧ 0x620 + n ≤ need
  fold : ∃ n, FoldTablesC env p L.foldUsizeMapFoldRefTableH135d2bfa.idx n ∧ 0x620 + n ≤ need
  grind : ∃ n, GrindCheckC env p L.grindCheck.idx n ∧ 0x620 + n ≤ need
  sample : ∃ n, SampleC env p L.sample.idx n ∧ 0x620 + n ≤ need
  powers : ∃ n, PowersC env p L.powers.idx n ∧ 0x620 + n ≤ need
  dot : ∃ n, DotC env p L.dot.idx n ∧ 0x620 + n ≤ need
  ts : ∃ n, TableSumcheckC env p L.tableSumcheck.idx n ∧ 0x620 + n ≤ need
  fromElem : ∃ n, FromElemEC env p L.fromElemGlobal.idx n ∧ 0x620 + n ≤ need
  next : ∃ n, ZipNextC env p L.«next».idx n ∧ 0x620 + n ≤ need
  clone : ∃ n, CloneEC env p L.clone.idx n ∧ 0x620 + n ≤ need
  mleK : ∃ n, MultilinearEvalKC env p L.multilinearEvalK.idx n ∧ 0x620 + n ≤ need
  vk : ∃ n, VerifyKeccakC env p L.verifyKeccak.idx n ∧ 0x620 + n ≤ need
  ring : ∃ n, RingSwitchC env p L.ringSwitch.idx n ∧ 0x620 + n ≤ need
  box : ∃ n, BoxNewUninitC env p L.boxNewUninit.idx n ∧ 0x620 + n ≤ need
  extend : ∃ n, ExtendClaimsC env p L.extendDesugaredFilterMapH564fde45.idx n ∧ 0x620 + n ≤ need
  vso : ∃ n, VsoC env p L.verifyStackedOpening.idx n ∧ 0x620 + n ≤ need
  dropCC : ∃ n, DropVecColumnClaimC env p L.dropGlueVecColumnClaim.idx n ∧ 0x620 + n ≤ need
  dropVVF : ∃ n, DropSpecT env p L.dropGlueVecVecForm.idx n ∧ 0x620 + n ≤ need
  dropLay : ∃ n, DropLayoutSpecT env p L.dropGlueLayout.idx n ∧ 0x620 + n ≤ need
  dropRW : ∃ n, RingWeightDropC env p L.dropGlueRingWeight.idx n ∧ 0x620 + n ≤ need
  dropEvs : ∃ n, VecPairsDropC env p L.dropGlueVecTVecEVecEE.idx n ∧ 0x620 + n ≤ need
  dropSC : ∃ n, StackClaimsDropC env p L.dropGlueVecTStackWeightEE.idx n ∧ 0x620 + n ≤ need
  sliceIndexFail : AbortsH env p L.sliceIndexFail.idx 0
  panicFmt : AbortsH env p L.panicFmt.idx 0
  panicBoundsCheck : AbortsH env p L.panicBoundsCheck.idx 0
  halt : HaltH env p L.halt.idx

/-- **What every part may use**: the run's fixed facts, the frozen callees, the entry's `HoldsTH` precondition, the
exact stop and the return continuation. -/
structure Ok (V : Ent) (L : Link) (need : Nat) : Prop where
  fx : Fx V L need
  callees : Callees V.env V.p L need
  pre : HoldsTH.pre V.env need
    (fun regs m => WalkPre V.env V.bc V.pi V.pf V.bbs V.pbs V.live [] V.τ regs m ∧
      HeapPre V.env.alloc V.live [] V.τ m) V.ret V.top V.R0 V.m0
  hstop : Stops V
  hk : Rets V

/-- The values of table `t` (the inner loop's count). -/
def nv (v : Cut.V) (t : Nat) : Nat := (v.evs.getD t ([], [])).2.length

/-! ## The heads: every state at a cut is total (labels in the docstrings; `pc = 2 label`) -/

/-- `C1`, label 151. -/
def K1 (V : Ent) : Prop := From V (V.on C1) 302

/-- `C2`, label 215, at the Model's values `v`. -/
def K2 (V : Ent) (v : Cut.V) : Prop := ∀ k, From V (fun lv r M => V.on C2 lv r M v k) 430

/-- `C3`, label 301. -/
def K3 (V : Ent) (v : Cut.V) : Prop := ∀ k, From V (fun lv r M => V.on C3 lv r M v k) 602

/-- `C4`, label 432. -/
def K4 (V : Ent) (v : Cut.V) : Prop := ∀ k, From V (fun lv r M => V.on C4 lv r M v k) 864

/-- `C5`, label 586. -/
def K5 (V : Ent) (v : Cut.V) : Prop := ∀ k, From V (fun lv r M => V.on C5 lv r M v k) 1172

/-- `C6`, label 639, at table `t`. -/
def K6 (V : Ent) (v : Cut.V) (t : Nat) : Prop := ∀ k, From V (fun lv r M => V.on C6 lv r M v k t) 1278

/-- `C7`, label 662, at table `t`'s value `j`. -/
def K7 (V : Ent) (v : Cut.V) (t j : Nat) : Prop :=
  ∀ k bN, From V (fun lv r M => V.on C7 lv r M v k t j bN) 1324

/-- `CT`, label 709. -/
def KT (V : Ent) (v : Cut.V) : Prop := ∀ k, From V (fun lv r M => V.on CT lv r M v k) 1418

/-- `C8`, label 756, after `n` public claims. -/
def K8 (V : Ent) (v : Cut.V) (n : Nat) : Prop := ∀ k bQ, From V (fun lv r M => V.on C8 lv r M v k n bQ) 1512

/-- `C8x`, label 840. -/
def K8x (V : Ent) (v : Cut.V) : Prop := ∀ k, From V (fun lv r M => V.on C8x lv r M v k) 1680

/-- `C9`, label 908. -/
def K9 (V : Ent) (v : Cut.V) : Prop := ∀ k, From V (fun lv r M => V.on C9 lv r M v k) 1816

/-- `C10`, label 998. -/
def K10 (V : Ent) (v : Cut.V) : Prop := ∀ k, From V (fun lv r M => V.on C10 lv r M v k) 1996

/-- `COk`, label 1197. -/
def KOk (V : Ent) : Prop := ∀ k bS bT bF bQ, From V (fun lv r M => V.on COk lv r M k bS bT bF bQ) 2394

/-- `E522`, label 522. -/
def KE522 (V : Ent) : Prop := From V (V.on E522) 1044

/-- `E511`, label 511. -/
def KE511 (V : Ent) : Prop := ∀ bA, From V (fun lv r M => V.on E511 lv r M bA) 1022

/-- `E501`, label 501. -/
def KE501 (V : Ent) : Prop := ∀ bA bR, From V (fun lv r M => V.on E501 lv r M bA bR) 1002

/-- `E498`, label 498. -/
def KE498 (V : Ent) : Prop := ∀ bA bR bL, From V (fun lv r M => V.on E498 lv r M bA bR bL) 996

/-- `E488`, label 488. -/
def KE488 (V : Ent) : Prop := ∀ bA bR bL bH, From V (fun lv r M => V.on E488 lv r M bA bR bL bH) 976

/-- `E477`, label 477. -/
def KE477 (V : Ent) : Prop := ∀ bA bR bL bH bO, From V (fun lv r M => V.on E477 lv r M bA bR bL bH bO) 954

/-- `E479`, label 479. -/
def KE479 (V : Ent) : Prop := ∀ bA bR bL bH bO, From V (fun lv r M => V.on E479 lv r M bA bR bL bH bO) 958

/-- `E437`, label 437. -/
def KE437 (V : Ent) : Prop :=
  ∀ bA bR bL bH bO bB, From V (fun lv r M => V.on E437 lv r M bA bR bL bH bO bB) 874

/-- `E1079`, label 1079. -/
def KE1079 (V : Ent) : Prop := ∀ k, From V (fun lv r M => V.on E1079 lv r M k) 2158

/-- `E1068`, label 1068. -/
def KE1068 (V : Ent) : Prop := ∀ k, From V (fun lv r M => V.on E1068 lv r M k) 2136

/-- `E1053`, label 1053. -/
def KE1053 (V : Ent) : Prop := ∀ k, From V (fun lv r M => V.on E1053 lv r M k) 2106

/-! ## The goals -/

/-- **P1** (labels 0 to 150): the prologue, the inlined `Transcript::new` (`memset` 122 and 135, `keccak_f` 125,
`memcpy` 130 and 142), `next_scalars(8)` (150). -/
def G1 : Prop := ∀ V L need, Ok V L need → K1 V → At V 0 V.R0 V.m0

/-- **P2** (labels 151 to 214, 305 to 326): the announced scalars' checks (the high limbs' loop 158 to 164),
`table_rows` (alloc 180), the rate's check, `build_layout` (214); `next_scalars`' `Err` (308) to `E522`, the high
limbs' `Err` (312) to `E511` or `E522`, the rate's (318) to `E501`. -/
def G2 : Prop := ∀ V L need, Ok V L need →
  (∀ v, K2 V v) → KE522 V → KE511 V → KE501 V → K1 V

/-- **P3** (labels 215 to 300, 323 to 345): the layout copied, the stack's log checked, `commit` (`next_scalars(2)`
236), `read_ood` (260), `verify_bus_balance` (277), the tables' fold (300); `build_layout`'s `Err` to `E501`, the
stack's log and `next_scalars(2)`'s to `E498`, `read_ood`'s to `E488`, `verify_bus_balance`'s to `E477`. -/
def G3 : Prop := ∀ V L need, Ok V L need →
  (∀ v, K3 V v) → KE501 V → KE498 V → KE488 V → KE477 V → ∀ v, K2 V v

/-- **P4** (labels 301 to 431): `grinding_bits(n_constraints + 3)` inlined (346 to 428), `grind_check` (431). -/
def G4 : Prop := ∀ V L need, Ok V L need → (∀ v, K4 V v) → ∀ v, K3 V v

/-- **P5** (labels 432 to 585, 434 to 436): `sample` (541), `powers` (549), `dot` (562), `table_sumcheck` (585);
`grind_check`'s `Err` (433) to `E437`. -/
def G5 : Prop := ∀ V L need, Ok V L need → (∀ v, K5 V v) → KE437 V → ∀ v, K4 V v

/-- **P6** (labels 586 to 638, 823 to 839): the evaluations and the claims moved to the frame, the tables' zip;
`table_sumcheck`'s `Err` (590) through `xi`'s powers' free to `E437`. -/
def G6 : Prop := ∀ V L need, Ok V L need → (∀ v, K6 V v 0) → KE437 V → ∀ v, K5 V v

/-- **P7, the tables' head** (labels 639 to 661, 674 to 708, 632 to 638): table `t`'s `reserve` (705) and its first
value's point cloned (alloc 685, `memcpy` 698); with no values, the next table or past the loop. -/
def GC6 : Prop := ∀ V L need, Ok V L need → ∀ v t,
  (0 < nv v t → K7 V v t 0) → (nv v t = 0 → t + 1 < 6 → K6 V v (t + 1)) →
  (nv v t = 0 → t + 1 = 6 → KT V v) → K6 V v t

/-- **P7, the values' head** (labels 662 to 673, 674 to 699, 632 to 638): value `j`'s claim stored; the next value's
point cloned, or the next table, or past the loop. -/
def GC7 : Prop := ∀ V L need, Ok V L need → ∀ v t j,
  (j + 1 < nv v t → K7 V v t (j + 1)) → (j + 1 = nv v t → t + 1 < 6 → K6 V v (t + 1)) →
  (j + 1 = nv v t → t + 1 = 6 → KT V v) → K7 V v t j

/-- **P8, to the public claims' head** (labels 709 to 755, 811 to 822): `sample` (711), `committed(0)`,
`from_elem` (724), `public_point[0]` (727), the zip, `next` (752); `committed(0)`'s `None` to `E1079`. -/
def GT : Prop := ∀ V L need, Ok V L need → (∀ v, K8 V v 0) → KE1079 V → ∀ v, KT V v

/-- **P8, the public claims' head** (labels 756 to 810, 1010 to 1032): claim `n`'s `clone` (763),
`multilinear_eval::<K>` (770), its push (`grow_one` 809), `next` (803); `multilinear_eval`'s `Err` to `E1068`. -/
def GC8 : Prop := ∀ V L need, Ok V L need → ∀ v n,
  (n + 1 < 2 → K8 V v (n + 1)) → (n + 1 = 2 → K8x V v) → KE1068 V → K8 V v n

/-- **P9** (labels 840 to 907, 1003 to 1009, 1265 to 1270): the Keccak row's checks (842, 851), `verify_keccak`
(862), the output claim's push (`grow_one` 1268), `ring_switch` (907); `verify_keccak`'s `Err` to `E1068`. -/
def G9 : Prop := ∀ V L need, Ok V L need → (∀ v, K9 V v) → KE1068 V → ∀ v, K8x V v

/-- **P10** (labels 908 to 997, 1033 to 1052, 1292 to 1295): `committed(QKECCAK)`, `Box::new_uninit` (934),
`extend_desugared` (968), the OOD claim's push (`grow_one` 1294), `verify_stacked_opening` (997); `ring_switch`'s
`Err` and `committed(QKECCAK)`'s `None` (after the ring weight's drop) to `E1053`. -/
def G10 : Prop := ∀ V L need, Ok V L need → (∀ v, K10 V v) → KE1053 V → ∀ v, K9 V v

/-- **P11** (labels 998 to 1002, 1138 to 1197, 1271 to 1291, 1059 to 1067): `finish`, the `Summary` written; the
opening's `Err` and `finish`'s (codes 8 and 9) through the stack claims' drop and the slices' free to `E1068`. -/
def G11 : Prop := ∀ V L need, Ok V L need → KOk V → KE1068 V → ∀ v, K10 V v

/-- **The `Ok` return** (labels 1197 to 1264, 522 to 536): the frees, the epilogue, the `ret` to `Rets`. -/
def GOk : Prop := ∀ V L need, Ok V L need → KOk V

/-- **`E1053`** (labels 1053 to 1067): the slices' buffer freed. -/
def GE1053 : Prop := ∀ V L need, Ok V L need → KE1068 V → KE1053 V

/-- **`E1068`** (labels 1068 to 1078): the public point freed. -/
def GE1068 : Prop := ∀ V L need, Ok V L need → KE1079 V → KE1068 V

/-- **`E1079`** (labels 1079 to 1137): the claims, the evaluations, the bus result's rest and `xi`'s powers dropped;
the OOD point's capacity tested (1136). -/
def GE1079 : Prop := ∀ V L need, Ok V L need → KE479 V → KE488 V → KE1079 V

/-- **`E437`** (labels 437 to 476): the bus result dropped. -/
def GE437 : Prop := ∀ V L need, Ok V L need → KE477 V → KE437 V

/-- **`E477`** (labels 477 to 487): the OOD point freed. -/
def GE477 : Prop := ∀ V L need, Ok V L need → KE488 V → KE477 V

/-- **`E479`** (labels 479 to 487): the OOD point freed, past its capacity's test. -/
def GE479 : Prop := ∀ V L need, Ok V L need → KE488 V → KE479 V

/-- **`E488`** (labels 488 to 497): the halves freed. -/
def GE488 : Prop := ∀ V L need, Ok V L need → KE498 V → KE488 V

/-- **`E498`** (labels 498 to 500): the layout dropped. -/
def GE498 : Prop := ∀ V L need, Ok V L need → KE501 V → KE498 V

/-- **`E501`** (labels 501 to 510): `table_rows` freed; the announced buffer's capacity tested. -/
def GE501 : Prop := ∀ V L need, Ok V L need → KE511 V → KE522 V → KE501 V

/-- **`E511`** (labels 511 to 521): the announced buffer freed. -/
def GE511 : Prop := ∀ V L need, Ok V L need → KE522 V → KE511 V

/-- **The `Err` return** (labels 522 to 536): the epilogue, the `ret` to `Rets`'s `none` arm. -/
def GE522 : Prop := ∀ V L need, Ok V L need → KE522 V

/-! ## The run's fixed facts -/

/-- **The run's fixed facts from the entry's precondition**: the frame's numbers, the stack, its alignment, the
windows and `sp` are `HoldsTH.pre`'s at `top = sp + 0x620`; the rest are the template's and the environment's. -/
theorem fx_of_pre {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hA1 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64)
    (hn : GenF.Needs.Verifier.Walk ≤ need) (V : Ent) (hae : V.env.alloc = AllocEnv.image)
    (hpi : V.p = p) (hi : V.i = i) (hsp : V.sp = V.top + 0xfffffffffffff9e0#64)
    (h : HoldsTH.pre V.env need
      (fun regs m => WalkPre V.env V.bc V.pi V.pf V.bbs V.pbs V.live [] V.τ regs m ∧
        HeapPre V.env.alloc V.live [] V.τ m) V.ret V.top V.R0 V.m0) :
    Fx V L need := by
  obtain ⟨⟨⟨-, hr0⟩, hstk, -, ⟨hpre, hheap⟩, h16⟩, hW⟩ := h
  have hn' : 36272 ≤ need := hn
  have ht := hW.top_le
  have e : V.sp + 0x620#64 = V.top := by rw [hsp]; bv_omega
  have eN : V.sp.toNat + 0x620 = V.top.toNat := by
    rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have es : Cut.spOf V.R0 = V.sp := by rw [hsp, Cut.spOf, hr0]; bv_omega
  refine { ctx := ?_, hL := hpi ▸ hL, hA, hA1, needLe := hn, hsp, r0sp := hr0, pre := hpre }
  exact
    { hp := by rw [← hpi, ← hi] at hp; exact hp
      hae, top := e, spN := eN, stk := hstk, fsn := by show 0x620 ≤ need; omega, fs16 := by decide
      al := h16, win := hW, hheap, lohi := by decide, hifs := by decide
      km := fun M M' h hs => by
        have key : ∀ o, o < 0x620 → 0x5b8 ≤ o → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
          fun o h1 h2 => by
            show M'.getMem (Cut.spOf V.R0 + _) = M.getMem (Cut.spOf V.R0 + _)
            rw [es]; exact h o h1 (Or.inr h2)
        obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hs
        exact ⟨(key _ (by decide) (by decide)).trans s1, (key _ (by decide) (by decide)).trans s2,
          (key _ (by decide) (by decide)).trans s3, (key _ (by decide) (by decide)).trans s4,
          (key _ (by decide) (by decide)).trans s5, (key _ (by decide) (by decide)).trans s6,
          (key _ (by decide) (by decide)).trans s7, (key _ (by decide) (by decide)).trans s8,
          (key _ (by decide) (by decide)).trans s9, (key _ (by decide) (by decide)).trans s10,
          (key _ (by decide) (by decide)).trans s11, (key _ (by decide) (by decide)).trans s12,
          (key _ (by decide) (by decide)).trans s13⟩
      kr := fun _ _ _ _ => trivial }

/-! ## The composition -/

/-- **`walk` meets `WalkC`** from its parts' goals, its callees and the run's fixed facts at every entry. -/
def TotalOfPartsGoal : Prop :=
  ∀ (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) (L : Link), Callees env p L need →
    (∀ V : Ent, V.env = env → V.p = p → V.i = i → V.sp = V.top + 0xfffffffffffff9e0#64 →
      HoldsTH.pre env need
        (fun regs m => WalkPre env V.bc V.pi V.pf V.bbs V.pbs V.live [] V.τ regs m ∧
          HeapPre env.alloc V.live [] V.τ m)
        V.ret V.top V.R0 V.m0 → Fx V L need) →
    G1 → G2 → G3 → G4 → G5 → G6 → GC6 → GC7 → GT → GC8 → G9 → G10 → G11 → GOk →
    GE1053 → GE1068 → GE1079 → GE437 → GE477 → GE479 → GE488 → GE498 → GE501 → GE511 → GE522 →
    WalkC env p i need

/-- **`WalkC` from the parts**: the composition backwards from the returns, the `Err` ladder first; the tables' and
values' loops and the public claims' loop by downward induction on their counters, at fixed Model values. -/
theorem total_of_parts : TotalOfPartsGoal := by
  intro env p i need L hC hfx g1 g2 g3 g4 g5 g6 gC6 gC7 gT gC8 g9 g10 g11 gOk gE1053 gE1068 gE1079 gE437 gE477
    gE479 gE488 gE498 gE501 gE511 gE522 bc pi pf bbs pbs live own τ Qc ret top rest regs m hpre hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let V : Ent :=
    ⟨⟨env, p, i, Qc, ret, top, rest, regs, m, live, τ, top + 0xfffffffffffff9e0#64⟩, bc, pi, pf, bbs, pbs⟩
  have O : Ok V L need := ⟨hfx V rfl rfl rfl rfl hpre, hC, hpre, hstop, hk⟩
  -- the `Err` ladder and the `Ok` return
  have kE522 := gE522 V L need O
  have kE511 := gE511 V L need O kE522
  have kE501 := gE501 V L need O kE511 kE522
  have kE498 := gE498 V L need O kE501
  have kE488 := gE488 V L need O kE498
  have kE477 := gE477 V L need O kE488
  have kE479 := gE479 V L need O kE488
  have kE437 := gE437 V L need O kE477
  have kE1079 := gE1079 V L need O kE479 kE488
  have kE1068 := gE1068 V L need O kE1079
  have kE1053 := gE1053 V L need O kE1068
  have kOk := gOk V L need O
  -- from the opening back to the public claims
  have k10 := g11 V L need O kOk kE1068
  have k9 := g10 V L need O k10 kE1053
  have k8x := g9 V L need O k9 kE1068
  have k8 : ∀ v n, n < 2 → K8 V v n := fun v =>
    down 2 fun n _ ih => gC8 V L need O v n ih (fun _ => k8x v) kE1068
  have kT := gT V L need O (fun v => k8 v 0 (by decide)) kE1079
  -- the tables' and values' loops
  have k6 : ∀ v t, t < 6 → K6 V v t := fun v => down 6 fun t _ ih6 => by
    have k7 : ∀ j, j < nv v t → K7 V v t j :=
      down (nv v t) fun j _ ih7 => gC7 V L need O v t j ih7 (fun _ h => ih6 h) (fun _ _ => kT v)
    exact gC6 V L need O v t (fun h => k7 0 h) (fun _ h => ih6 h) (fun _ _ => kT v)
  -- from `table_sumcheck` back to the entry
  have k5 := g6 V L need O (fun v => k6 v 0 (by decide)) kE437
  have k4 := g5 V L need O k5 kE437
  have k3 := g4 V L need O k4
  have k2 := g3 V L need O k3 kE501 kE498 kE488 kE477
  have k1 := g2 V L need O k2 kE522 kE511 kE501
  exact g1 V L need O k1

end Rv64mc.ProofF.Walk

/-- info: 'Rv64mc.ProofF.Walk.fx_of_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Walk.fx_of_pre

/-- info: 'Rv64mc.ProofF.Walk.total_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Walk.total_of_parts
