/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Defs

  **The contract of `verify_bus_balance`** (wave B2, frozen for B4), `Model.verifyBusBalanceRust` (legacy
  `Spec/Bus/VerifyBusBalance.lean`, `Spec/Bus/BusR.lean`), `(layout: &Layout, transcript: &mut Transcript)
  -> Result<BusResult, VerifierError>`: the result's slot in `a0` (120 bytes, `GenF.Layouts.ResultBusResult`), the
  layout in `a1` (`LayoutAtH`, borrowing the bytecode at `Layout.bytecode`), the transcript in `a2`. The map is
  `campaign/faithful/maps/verify_bus_balance.md`; the cut predicates are in `Cut.lean`.

  **Its panics** (`VerifyBusBalanceFail`), each reached only where every step before it succeeds:

  * where the Model fails and the Rust panics (`absorb`'s assertion, a ground challenge waiting): the bus grind's
    (`grindFail`), the three inlined `next_scalar`s' (`nextScalarFail`: `shared`, `count`, `memory_final`) and the
    others' (`bytecode_final`, `bytecode_share`, `bytecode_value`), the callees' (`sumcheckFail`, `nextScalarsFail`
    in each GKR layer and the bytecode sumcheck), `dot`'s and `eq_eval`'s length assertions (`dotRust`,
    `PlacementRust.eqAbove`, `frameworkRust` are `none` there), and `Bytecode::evaluate`'s (`EvaluateFail`);
  * where the Model reads with `getD` or `take` and the Rust panics (map, finding 3), each excluded on a decodable
    input by a fact of `walk`'s layout (`Model.Complete.LayoutBuilt`, `buildLayoutRust`'s output, through
    `LayoutBuilt.bounds : LayoutBounds`) or of the Model's own shapes:
    - `point[..log_memory]`, `point[..log_bytecode]` (labels 3538, 3544): the GKR's point has `depth` coordinates
      (`SimR.gkrLoop`'s length), and `logMemory_le_pushDepth`, `logBytecode_le_pushDepth` (`LayoutBounds`);
    - `memory[column]` in `try_map`: `memory` has the two scalars of `next_scalars(2)`, columns `0`, `1`;
    - `forms[owner]`, `tables[owner]` (3574, 3579): `walk`'s tables are `tablesRust`, whose opcodes are `0 .. 5`, and
      every block's owner is its table's opcode (`busBlocksRust`), below `|tables| = |forms| = 6`;
    - `forms[owner][side]` (3569): every row is `vec![Form::default(); 3]` and `side < 3`;
    - `side_weights[slot]` (3556): a push or pull block has at most `16` coordinates (`tablesRust`'s flushes: at most
      `9`, and `16` for `KECCAK`), `weights` has `16`; a count block has one coordinate, `[ONE]` one weight;
    - `point[..block.log_rows]` (3492): a push block's `log_rows` is a stacked size, at most the push depth
      (`stackOffsets_size_le`); every table pushes (each flush is a push and pull pair, `Flushes::pair`, and every
      table has its state flush), so a pull or count block's `log_rows`, its table's height, is a push block's too;
    - `Form::evaluate`'s `column[index]` (`FormFail`): every monomial index of a flush's coordinate, and every count
      column, is below its table's width, `padding`'s length (`tablesRust`);
    - `tree_values[side]` (3595): the GKR's values are three, `children.map(..)` over three trees.
    The `#eval`s behind the `tablesRust` facts are in the wave's defence; `EvaluateFail` is excluded by
    `Bytecode::new`'s shape (every position below its block's length, at most `2^14`), not by `walk`.
  * `capacity_overflow` (2096, `vec![_; point.len()]` of 24-byte elements) is dead: `depth < 64` bounds the point.

  **`Pre`.** Nothing owned. The transcript `t` at `a2` owning `bs`, and the slot (120 bytes) at `a0`, as a heap-using
  transcript method asks (T's `TranscSlotPre`). The layout `l` at `a1` (`LayoutAtH`, owning `bl`), its 192 bytes
  readable and kept (`ReadAtH`, `KeptH`: the code reads it at labels 2447, 2742, 2782, after allocating), each block
  in use and 8-aligned; every framework size and every block's `log_rows` at most the push depth (closure 3's
  `SelectorsC` asks it of the pull and count layouts' placements, map finding 3, R1-5; true of `build_layout`'s);
  the bytecode `bc` at the layout's `bytecode` word (`BytecodeAtH`, owning `bbs`), likewise, its `len` below
  `2^64` (`EvaluatePre` asks it; `newRust_len_lt` gives it of `Bytecode::new`'s).
  The layout, the bytecode and their blocks apart from the slot and the transcript, which the code writes first
  (`BusR`'s apartness).

  **`Post`.** No panic; where `verifyBusBalanceRust l bc` gives `(r, t')`, `Ok` with the `BusResult` of `r` at the
  slot (`BusResultAtH`) owning new blocks, the claims' capacity `4` (`walk` grows that vector; review M4), the live
  set those blocks and the entry's, the transcript `t'` at the same address with the same proof; where it is `none`,
  `Err` (the niche word, its payload a `VerifierError` variant, `ErrWordOk`) and the live set as it was.

  ## Main definitions

  * `Then`, `gkrStepFail`, `gkrLoopFail`, `sideFail`, `VerifyBusBalanceFail`, `BusResultAtH`
  * `blockBuildP`, `blockStep`, `blocksP`, `sideP`, `layerP`, `gkrP`, `vbbP`
  * `VerifyBusBalancePre`, `VerifyBusBalancePost`, `VerifyBusBalanceOut`, `VerifyBusBalanceC`
-/

import Rv64mcFaithful.ProofF.Bus.Pending
import Rv64mcFaithful.ProofF.Bus.BusLayout.Defs
import Rv64mcFaithful.ProofF.Bus.FromElemForms.Defs
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Defs
import Rv64mcFaithful.ProofF.Layout.FormEval.Defs
import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mc.Model.Bus

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.BytecodeNew (BytecodeAtH)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail evaluateP)
open Rv64mc.ProofF.Layout.FormEval (FormFail)
open Rv64mc.ProofF.Bus.BusLayout (busLayoutP)
open Rv64mc.ProofF.Bus.FromElemForms (fromElemFormsP)
open Rv64mc.Spec.Transcript (Apart)

/-! ## The panics -/

/-- **`x` succeeds from `t` and `k` holds of its value and transcript.** -/
def Then {α : Type} (x : Model.TM α) (t : Model.TState) (k : α → Model.TState → Prop) : Prop :=
  ∃ a t', x.run t = some (a, t') ∧ k a t'

/-- **A GKR layer's panic** (`Model.gkrStepRust layer values point`): the combiner's grind (zero bits, compiled
out), the sumcheck's, a child's `next_scalars`', the `y` grind's. -/
def gkrStepFail (layer : ℕ) (values point : List E) (t : Model.TState) : Prop :=
  let step := if layer % 2 = 1 then 1 else 2
  let g := Model.grindingBitsRust (BitVec.ofNat 128 (3 - 1))
  let gy := Model.grindingBitsRust (BitVec.ofNat 128 (step <<< (if layer == step then 1 else 0)))
  grindFail g t ∨ Then (Model.TM.grindCheck g) t fun _ t => Then Model.TM.sample t fun comb t =>
    sumcheckFail ((1 <<< step) + 1) (point.map some) ([], Model.polyEvalRust values comb) t ∨
    Then (Model.TM.sumcheck (Model.polyEvalRust values comb) ((1 <<< step) + 1) (point.map some)) t fun xc t =>
    nextScalarsFail (1 <<< step) t ∨ Then (Model.TM.nextScalars (1 <<< step)) t fun c0 t =>
    nextScalarsFail (1 <<< step) t ∨ Then (Model.TM.nextScalars (1 <<< step)) t fun c1 t =>
    nextScalarsFail (1 <<< step) t ∨ Then (Model.TM.nextScalars (1 <<< step)) t fun c2 t =>
    Then (Model.TM.whenChecked (Model.TM.require
      (xc.2 = Model.polyEvalRust ([c0, c1, c2].map fun child ↦ child.foldl (· * ·) 1) comb))) t fun _ t =>
    grindFail gy t

/-- **The GKR loop's panic** (`Model.gkrLoopRust`): a layer's, every layer before it succeeding. -/
def gkrLoopFail (layer : ℕ) (values point : List E) (t : Model.TState) : Prop :=
  if _h : 0 < layer then
    gkrStepFail layer values point t ∨ Then (Model.gkrStepRust layer values point) t fun vp t' =>
      gkrLoopFail (layer - if layer % 2 = 1 then 1 else 2) vp.1 vp.2 t'
  else False
termination_by layer
decreasing_by split <;> omega

/-- **A side's panic** (`Model.sideRust`): an `eq_eval` or `dot` length assertion (where the Model's `Option` is
`none`), or for a block the loop reaches (`tables.zip blocks`), an index the Model reads with `getD` (map, finding
3), or `tree_values[side]`. -/
def sideFail (tables : List Model.TableRust) (point treeValues : List E) (forms : List (List Form)) (side : ℕ)
    (blocks : List BusBlock) (sl : Model.BusLayoutRust) (fps sw : List E) (beta : E) : Prop :=
  (∃ p ∈ sl.framework, p.eqAbove point = none) ∨ (∃ p ∈ sl.tables, p.eqAbove point = none) ∨
    (∃ fsel, sl.framework.mapM (·.eqAbove point) = some fsel ∧
      Model.dotRust fsel (fps.map (beta + ·)) = none) ∨
    (∃ b ∈ blocks.take sl.tables.length, forms.length ≤ b.owner ∨ (forms.getD b.owner []).length ≤ side ∨
      sw.length < b.coordinates.length ∨ tables.length ≤ b.owner ∨ point.length < b.logRows ∨
      FormFail (Model.blockFormRust b sw beta) (tables.getD b.owner default).padding) ∨
    treeValues.length ≤ side

/-- **`verify_bus_balance`'s panic**: a step's, every step before it succeeding (see the module docstring). -/
def VerifyBusBalanceFail (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState) : Prop :=
  let pushL := Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push
  let pullL := Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull
  let countL := Model.busLayoutRust [] l.count
  let bits := Model.busGrindingBitsRust pushL.depth
  pushL.depth < 64 ∧ (grindFail bits t ∨ Then (Model.TM.grindCheck bits) t fun _ t =>
    Then (Model.TM.samples (1 <<< 4)) t fun weights t => Then Model.TM.sample t fun beta t =>
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun shared t =>
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun count t =>
    gkrLoopFail pushL.depth [shared, shared, count] [] t ∨
    Then (Model.gkrLoopRust pushL.depth [shared, shared, count] []) t fun vp t =>
    Then (Model.TM.whenChecked (Model.TM.require (count ≠ 0))) t fun _ t =>
    vp.2.length < l.logMemory ∨ vp.2.length < l.logBytecode ∨
    nextScalarsFail 2 t ∨ Then (Model.TM.nextScalars 2) t fun memory t =>
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun memoryFinal t =>
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun bytecodeFinal t =>
    memory.length < 2 ∨
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun share t =>
    sumcheckFail 3 (List.replicate 4 none) ([], share) t ∨
    Then (Model.TM.sumcheck share 3 (List.replicate 4 none)) t fun sc t =>
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun bv t =>
    (t.checked = true ∧ (Model.dotRust (Model.eqKernelRust sc.1) weights = none ∨
      ∃ d, Model.dotRust (Model.eqKernelRust sc.1) weights = some d ∧ sc.2 = d * bv ∧
        EvaluateFail bc (vp.2.take l.logBytecode ++ sc.1))) ∨
    Then (Model.TM.whenChecked (do
      let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust sc.1) weights)
      Model.TM.require (sc.2 = d * bv)
      let v ← Model.TM.ofOption (Model.evaluateRust bc (vp.2.take l.logBytecode ++ sc.1))
      Model.TM.require (v = bv))) t fun _ _ =>
    let mi := Model.indexMleRust (vp.2.take l.logMemory)
    let bi := Model.indexMleRust (vp.2.take l.logBytecode)
    let fw := Model.frameworkRust weights memory mi bi share (Model.gpowRust 0) 1 1
    let fwPull := Model.frameworkRust weights memory mi bi share
      (Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) memoryFinal bytecodeFinal
    let forms0 := List.replicate l.tables.length (List.replicate 3 ({} : Form))
    fw = none ∨ fwPull = none ∨ ∃ fpush fpull, fw = some fpush ∧ fwPull = some fpull ∧
      (sideFail l.tables vp.2 vp.1 forms0 0 l.push pushL fpush weights beta ∨
        ∃ r0, Model.sideRust l.tables vp.2 vp.1 forms0 0 l.push pushL fpush weights beta = some r0 ∧
          (sideFail l.tables vp.2 vp.1 r0.1 1 l.pull pullL fpull weights beta ∨
            ∃ r1, Model.sideRust l.tables vp.2 vp.1 r0.1 1 l.pull pullL fpull weights beta = some r1 ∧
              sideFail l.tables vp.2 vp.1 r1.1 2 l.count countL [] [1] 0)))

/-! ## The result -/

/-- **A `BusResult` at `a` owning `bs`**: its claims, `bytecode_point`, `point`, `forms` and `totals`, at
`GenF.Layouts.BusResult`'s offsets, each owning its part of `bs` in that order. -/
def BusResultAtH (M : MachineState) (a : Word) (r : Model.BusResultRust) (bs : List Hole) : Prop :=
  ∃ b1 b2 b3 b4 b5,
    ColumnClaimsAtH M (a + BitVec.ofNat 64 GenF.Layouts.BusResult.claims) r.claims b1 ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.BusResult.bytecode_point) (r.bytecodePoint.map Model.limbs) b2 ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.BusResult.point) (r.point.map Model.limbs) b3 ∧
    FormVecsAtH M (a + BitVec.ofNat 64 GenF.Layouts.BusResult.forms) r.forms b4 ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.BusResult.totals) (r.totals.map Model.limbs) b5 ∧
    bs = b1 ++ b2 ++ b3 ++ b4 ++ b5

/-! ## The peak -/

/-- **A block's form**, built from `constant(_)` (one 40-byte term, capacity `1`) by its coordinates' `add_scaled`s:
the cost of their allocations (L's `addScaledP` at the capacity each call meets, which `AddScaledC`'s post pins to
`capTo`), the form, its capacity. The weights' values change neither a form's shape nor its capacities. -/
def blockBuildP (b : BusBlock) : Nat × Form × Nat :=
  b.coordinates.foldl (fun acc c => (acc.1 + addScaledP acc.2.1 c acc.2.2, Model.addScaledRust acc.2.1 c 0,
      capTo acc.2.2 (Model.addScaledRust acc.2.1 c 0).terms.length))
    (alignSize GenF.Layouts.VecUsizeE.byteSize, Model.constantRust 0, 1)

/-- **A side's forms after a block**: `forms[owner][side]` gains the block's form, and its capacity follows `capTo`
(`caps` beside `forms`, row by row). -/
def blockStep (side : Nat) (fc : List (List Form) × List (List Nat)) (b : BusBlock) :
    List (List Form) × List (List Nat) :=
  let f := (fc.1.getD b.owner []).getD side {}
  let k := (fc.2.getD b.owner []).getD side 0
  let f' := Model.addScaledRust f (blockBuildP b).2.1 0
  (fc.1.modify b.owner fun row => row.modify side fun _ => f',
    fc.2.modify b.owner fun row => row.modify side fun _ => capTo k f'.terms.length)

/-- **A side's block loop's allocations**: each block's form, and its `add_scaled` into `forms[owner][side]` at the
capacity that form has reached. -/
def blocksP (side : Nat) : List (List Form) × List (List Nat) → List BusBlock → Nat
  | _, [] => 0
  | fc, b :: bs =>
    (blockBuildP b).1 + addScaledP ((fc.1.getD b.owner []).getD side {}) (blockBuildP b).2.1
      ((fc.2.getD b.owner []).getD side 0) + blocksP side (blockStep side fc b) bs

/-- **A side's allocations** for `nf` framework blocks, at a point of `depth` coordinates: both selector vectors
(`SelectorsC`'s peak), `shifted`, the blocks, `totals`' growth. -/
def sideP (side nf depth : Nat) (fc : List (List Form) × List (List Nat)) (blocks : List BusBlock) : Nat :=
  (if nf = 0 then 0 else allocP (GenF.Layouts.E.byteSize * nf) + eqAboveP depth) +
    (if blocks = [] then 0 else allocP (GenF.Layouts.E.byteSize * blocks.length) + eqAboveP depth) +
    allocP (GenF.Layouts.E.byteSize * nf) + blocksP side fc blocks + alignSize (4 * GenF.Layouts.E.byteSize)

/-- **A GKR layer's allocations** at `layer`, after `plen` coordinates: `equalities`, the sumcheck's peak, the
children's buffer and `next_scalars`, `products`, `y`, `values` and the `multilinear_eval` copies, the new point. -/
def layerP (layer plen : Nat) : Nat :=
  let step := if layer % 2 = 1 then 1 else 2
  allocP (GenF.Layouts.OptionE.byteSize * plen) + sumcheckP (2 ^ step + 1) plen +
    alignSize (4 * GenF.Layouts.Vec.byteSize) + 3 * collectP (2 ^ step) +
    alignSize (3 * GenF.Layouts.E.byteSize) + allocP (GenF.Layouts.E.byteSize * step) +
    alignSize (4 * GenF.Layouts.E.byteSize) + 3 * allocP (GenF.Layouts.E.byteSize * 2 ^ step) +
    allocP (GenF.Layouts.E.byteSize * (step + plen))

/-- **The GKR loop's allocations** from `layer`, after `plen` coordinates. -/
def gkrP (layer plen : Nat) : Nat :=
  if _h : 0 < layer then
    layerP layer plen + gkrP (layer - if layer % 2 = 1 then 1 else 2) (plen + if layer % 2 = 1 then 1 else 2)
  else 0
termination_by layer
decreasing_by split <;> omega

/-- **The peak and drift** (an upper bound: every allocation's aligned size, the callees' peaks and the transients
included), a function of the layout's shape and the bytecode. The forms' terms start at capacity `0`:
`FromElemFormPost` gives the row's three forms `Form::default()`'s capacity, `0`, and `FromElemFormsPost` the clones
`0` and the last row the row's own (capacity review R1). -/
def vbbP (l : Model.LayoutRust) (bc : Model.BytecodeRust) : Nat :=
  let d := (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth
  let e := GenF.Layouts.E.byteSize
  let fc0 := (List.replicate l.tables.length (List.replicate 3 ({} : Form)), List.replicate l.tables.length
    (List.replicate 3 0))
  let fc1 := l.push.foldl (blockStep 0) fc0
  let fc2 := l.pull.foldl (blockStep 1) fc1
  busLayoutP (3 + l.push.length) 3 + busLayoutP (3 + l.pull.length) 3 + busLayoutP l.count.length 0 +
    alignSize (16 * e) + alignSize (3 * e) + gkrP d 0 + collectP 2 + 2 * allocP (e * l.logMemory) +
    alignSize (2 * GenF.Layouts.ColumnClaim.byteSize) + alignSize (4 * GenF.Layouts.ColumnClaim.byteSize) +
    allocP (e * l.logMemory) + allocP (e * l.logBytecode) + sumcheckP 3 4 + allocP (e * (l.logBytecode + 4)) +
    eqKernelP 4 + evaluateP bc (l.logBytecode + 4) + 2 * alignSize (3 * e) +
    alignSize (3 * GenF.Layouts.Form.byteSize) + fromElemFormsP l.tables.length 3 +
    sideP 0 3 d fc0 l.push + sideP 1 3 d fc1 l.pull + sideP 2 0 d fc2 l.count

/-! ## The contract -/

/-- The bytecode's address, the layout's `bytecode` word. -/
def bcAddr (m : MachineState) (a : Word) : Word := m.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.bytecode)

/-- **The precondition** (see the module docstring). -/
def VerifyBusBalancePre (env : EnvH) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState)
    (bs bl bbs : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧
    -- the slot and the transcript
    TranscSlotPre env live bs (regs .x2) (regs .x12) (regs .x10) GenF.Layouts.ResultBusResult.byteSize t m ∧
    -- the layout
    LayoutAtH m (regs .x11) l (bcAddr m (regs .x11)) bl ∧
    ReadAtH live (regs .x2) (regs .x11) GenF.Layouts.Layout.byteSize ∧
    KeptH env live [] (regs .x2) (regs .x11) GenF.Layouts.Layout.byteSize ∧
    (∀ b ∈ bl, b ∈ live ∧ b.addr % 8 = 0) ∧
    -- every placement within the push depth (`SelectorsC`'s `Pre`, which excludes `eq_above`'s panic; map, R1-5)
    l.logMemory ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth ∧
    l.logBytecode ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth ∧
    (∀ b ∈ l.push ++ l.pull ++ l.count,
      b.logRows ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth) ∧
    -- the push depth positive: the GKR's depth-0 path (645 to 2097) is dead (review R3-4)
    0 < (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth ∧
    -- the bytecode
    BytecodeAtH m (bcAddr m (regs .x11)) bc bbs ∧ bc.len < 2 ^ 64 ∧
    ReadAtH live (regs .x2) (bcAddr m (regs .x11)) GenF.Layouts.Bytecode.byteSize ∧
    KeptH env live [] (regs .x2) (bcAddr m (regs .x11)) GenF.Layouts.Bytecode.byteSize ∧
    (∀ b ∈ bbs, b ∈ live ∧ b.addr % 8 = 0) ∧
    -- what is read apart from what is written
    Apart (regs .x11) GenF.Layouts.Layout.byteSize (regs .x10) GenF.Layouts.ResultBusResult.byteSize ∧
    Apart (regs .x11) GenF.Layouts.Layout.byteSize (regs .x12) GenF.Layouts.Transcript.byteSize ∧
    Apart (bcAddr m (regs .x11)) GenF.Layouts.Bytecode.byteSize (regs .x10)
      GenF.Layouts.ResultBusResult.byteSize ∧
    Apart (bcAddr m (regs .x11)) GenF.Layouts.Bytecode.byteSize (regs .x12) GenF.Layouts.Transcript.byteSize ∧
    (∀ b ∈ bl ++ bbs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultBusResult.byteSize ∧
      Apart (BitVec.ofNat 64 b.addr) b.size (regs .x12) GenF.Layouts.Transcript.byteSize)

/-- **The postcondition**: no panic; the Model's `BusResult` at the slot (new blocks) and its transcript, or `Err`
and the live set as it was. -/
def VerifyBusBalancePost (env : EnvH) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState)
    (bs : List Hole) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  ¬ VerifyBusBalanceFail l bc t ∧
    match (Model.verifyBusBalanceRust l bc).run t with
    | some (r, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
        BusResultAtH m' (regs .x10) r bufs ∧
        m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
          4#64 ∧ TranscriptAtH env m' (regs .x12) t' bs ∧
        proofAddr m' (regs .x12) = proofAddr m (regs .x12)
    | none => live'.Perm live ∧
        m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag ∧
        ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)

/-- **What it writes besides its stack and the heap's free bytes**: the slot and the transcript. -/
def VerifyBusBalanceOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultBusResult.byteSize) ∨
    ((regs .x12).toNat ≤ a.toNat ∧ a.toNat < (regs .x12).toNat + GenF.Layouts.Transcript.byteSize)

/-- **The exact-stop contract of `verify_bus_balance`** (owner B2/B4). -/
def VerifyBusBalanceC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l bc t bs bl bbs, ContractXTH env p i need
    (VerifyBusBalancePre env l bc t bs bl bbs) (VerifyBusBalancePost env l bc t bs) VerifyBusBalanceOut
    (fun _ _ => vbbP l bc) (fun _ _ => vbbP l bc) (fun _ _ _ _ _ => VerifyBusBalanceFail l bc t)

end Rv64mc.ProofF.Bus.VerifyBusBalance
