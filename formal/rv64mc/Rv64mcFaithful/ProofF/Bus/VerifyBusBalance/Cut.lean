/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Cut

  **The cut predicates of `verify_bus_balance`** (wave B2): the bus grind, the weights and `beta`, the GKR's
  entry, its loop head and its exit, then the parts after the GKR to the result. Label `N` is the instruction at
  `0x80019220 + 4N`. Throughout, `R0` and `m0` are the entry's registers and memory, `live0` its live set;
  `sp = R0 .x2 - 0x5d0` is the function's stack pointer, `res`, `la`, `ta` the entry's `a0`, `a1`, `a2`.
  Each cut is a structure whose fields are the conjuncts the Python twin
  (`campaign/faithful/contract-fuzz/contracts/bus_b2_cuts.py`, `CUTS`) checks one by one, in the same order and
  under the same names. The Model's values at a cut are the structure's parameters, pinned by its `model` field.

  **The write set** (`VW`): the stack below the entry's `sp` (the callee-saved area included, which `Saved` pins),
  the allocator's static, the heap outside the entry's blocks, the slot and the transcript. Every cut carries `Fr`:
  `sp`, `FrameW (VW ..) m0 m`, `Saved`, and the transcript's `proofAddr`. Every state cut carries `HeapAt`: the live
  set the entry's and the blocks the cut names, up to order, the allocator in memory (`allocator`), and apart from it
  (`budget`, which only `BoolVerdict` needs) the heap's top within the parts' budget so far of the entry's `τ0` (the
  prefixes of `vbbP`, `vbbPSplit`; after the GKR, `spentTo`'s of `vbbParts`). Every cut owning the layouts' blocks
  `bL` states them (`LayoutsAt`): they are on this frame, inside the write set.

  **The cuts**: `Grd` (label 71, after `grind_check`), `Wts` (534, after `samples(16)` and `sample`), `Gkr0` (619,
  after `shared` and `count`), `GInv` (686, the loop's head with `layer > 0`: one of `gkrHeads`), `GkrOut` (2071,
  the loop done), the interior's `Smp k` (269, 380, 476, before the weights' duplexes) and the layer's `Sc` (766),
  `Ch1` (851), `Chk` (937), `Prod j k` (1013), `Prods` (1778), `Ys` (1843), `Vals` (1946), `MlCall` (1857 and 1903,
  the `multilinear_eval` calls), and the front's `Err` exits `ErrOut` (186),
  `ErrG` (2078), `ErrG2` (2083), `ErrL` (2355, 2461, 2482, 2603). After the GKR: `Mem` (2121), `Fin` (2208), `Cl`
  (2293), `Bs` (2403), `Bp` (2415), `Chkd` (2668), the side loop's head `SInv` (2797), the block loop's head `BInv`
  (2930), `Pw` (3156), `BOut` (3313), `SOut` (3395), `OkOut` (3448), and the call-site cuts `TryMapCall` (2228),
  `ClaimCall` (2241, 2273), `ScCall` (2328), `EvalCall` (2452), `FwCall` (2698, 2716), `FormsCall` (2747), `SelCall`
  (2829, 2840), `ShCall` (2851), `AsCoord` (3003), and the boundaries `AsForm` (3014) and `EvCall` (3253), which end
  their parts and so carry the block loop's state. The inlined transcript steps of the parts between
  them use T's `Shared/Lemmas/TranscriptStep.lean` (`7bdf1dd6e7`, not yet on this branch; an open dependency on T3):
  the projections `TranscriptAtH.ground_cases`, `.lane`, `.slot`, `.count`, `.streamLen`; `nextScalar_cursor`,
  `nextScalar_duplex`, `nextScalar_noDuplex`, `nextScalar_push`, `nextScalar_exhausted`; `TranscriptAtH.sample_take`,
  `.take_none`, `.sample_squeeze` and `Model.samples_snoc`; `of_inside`, `setCursor`, `push`, `clearGround`,
  `of_duplex`, `slot_addr`. Each cut's `transcript` field is `TranscriptAtH` at `R0 .x12` of the Model's transcript
  and its `model` field the Model run's result, the shape those lemmas consume.

  ## Main definitions

  * `busDepth`, `grdRun`, `wtsRun`, `gkr0Run`, `gkrHeads`, `layerStep`, `childrenRun`, `scRun`, `chRun`, `prods`,
    `ysRun`, `Head`, `VW`, `Saved`, `EsAt`, `vBuf`, `eBuf`, `childBufs`, `BufLive`, `BusLayoutAtH`, `LayoutsAt`,
    `layoutsP`, `vbbPSplit`, `gkrTop`, `lOwn`, `XAt`, `ChildrenAt`, `chOwn`, `layerErrRest`
  * after the GKR: `memRun`, `Mid`, `finRun`, `shareRun`, `Bcv`, `bvRun`, `chkdRun`, `fwRows`, `sideBlocks`,
    `sideArgs`, `fcAt`, `sidesTo`, `SideVals`, `sideVals`, `blocksTo`, `vbbParts`, `spentTo`, `vcapOf`, `clOwn`,
    `bpOwn`, `sideOwn`, `loopOwn`, `capsTo`, `fwPc`, `fwMc`, `fwBc`, `partialForm`, `partialCap`, `asFormP`,
    `spentTo_four`, `spentTo_twenty`
  * `Fr`, `HeapAt`, `LayoutRegs`, `Grd`, `Wts`, `GkrSlots`, `Gkr0`, `GkrConsts`, `GInv`, `GkrOut`, `Smp`, `LSlots`,
    `LHeap`, `Sc`, `Ch1`, `Chk`, `Prod`, `Prods`, `Ys`, `Vals`, `ErrCommon`, `ErrOut`, `ErrG`, `ErrG2`, `ErrL`,
    `MlCall`
  * `PostHd`, `Kept`, `MemAt`, `ClaimsAt`, `FinAt`, `ShareAt`, `SlotAt`, `BpAt`, `BlocksIn`, `Mem`, `Fin`, `Cl`, `Bs`,
    `Bp`, `Chkd`, `SideHd`, `RecordAt`, `RecordsAt`, `FormCapsAt`, `FormsAt`, `TotalsAt`, `Rest`, `SidesModel`, `SInv`,
    `LoopAt`, `BlocksModel`, `BInv`, `BOut`, `SOut`, `OkOut`, `TryMapCall`, `ClaimCall`, `ScCall`, `EvalCall`,
    `FwCall`, `FormsCall`, `SelCall`, `ShCall`, `AsCoord`, `AsForm`, `Pw`, `EvCall`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Defs
import Rv64mcFaithful.ProofF.Bus.TryMap.Defs
import Rv64mcFaithful.ProofF.Bus.Claim.Defs
import Rv64mcFaithful.ProofF.Bus.Framework.Defs
import Rv64mcFaithful.ProofF.Bus.Selectors.Defs
import Rv64mcFaithful.ProofF.Bus.Shifted.Defs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.BusLayout (busLayoutP)
open Rv64mc.ProofF.Bytecode.Evaluate (evaluateP EvaluatePre EvaluateFail)
open Rv64mc.ProofF.Bus.FromElemForms (fromElemFormsP FromElemFormsPre)
open Rv64mc.ProofF.Bus.TryMap (TryMapPre)
open Rv64mc.ProofF.Bus.Claim (ClaimPre)
open Rv64mc.ProofF.Bus.Framework (FrameworkPre)
open Rv64mc.ProofF.Bus.Selectors (SelectorsPre)
open Rv64mc.ProofF.Bus.Shifted (ShiftedPre)
open Rv64mc.ProofF.Layout.FormEval (FormEvalPre FormFail)

/-! ## The Model's stages -/

/-- The push layout's depth. -/
def busDepth (l : Model.LayoutRust) : Nat := (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth

/-- Up to label 71: the depth's check and the bus grind. -/
def grdRun (l : Model.LayoutRust) : Model.TM Unit := do
  Model.TM.require (busDepth l < 64)
  Model.TM.grindCheck (Model.busGrindingBitsRust (busDepth l))

/-- Up to label 534: the weights and `beta`. -/
def wtsRun (l : Model.LayoutRust) : Model.TM (List E × E) := do
  grdRun l
  let weights ← Model.TM.samples (1 <<< 4)
  let beta ← Model.TM.sample
  Pure.pure (weights, beta)

/-- Up to label 619: `shared` and `count`. -/
def gkr0Run (l : Model.LayoutRust) : Model.TM (List E × E × E × E) := do
  let (weights, beta) ← wtsRun l
  let shared ← Model.TM.nextScalar
  let count ← Model.TM.nextScalar
  Pure.pure (weights, beta, shared, count)

/-- **The GKR loop's heads with `layer > 0`**, from `layer`, `values`, `point` at `t`: each head's layer, values,
point and transcript, as `Model.gkrLoopRust` reaches them. -/
def gkrHeads (layer : ℕ) (values point : List E) (t : Model.TState) :
    List (ℕ × List E × List E × Model.TState) :=
  if _h : 0 < layer then
    (layer, values, point, t) :: match (Model.gkrStepRust layer values point).run t with
      | some ((v, p), t') => gkrHeads (layer - if layer % 2 = 1 then 1 else 2) v p t'
      | none => []
  else []
termination_by layer
decreasing_by split <;> omega

/-- `2 ^ step` scalars per child, `step` levels: one at an odd layer. -/
abbrev layerStep (L : ℕ) : ℕ := if L % 2 = 1 then 1 else 2

/-- `j` children of `n` scalars each, read in turn. -/
def childrenRun (n : ℕ) : ℕ → Model.TM (List (List E))
  | 0 => Pure.pure []
  | j + 1 => do
    let c ← Model.TM.nextScalars n
    let cs ← childrenRun n j
    Pure.pure (c :: cs)

/-- A layer's parts up to label 766: the grind, the combiner, the sumcheck (its `x` and claim). -/
def scRun (L : ℕ) (vs pt : List E) : Model.TM (E × List E × E) := do
  Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 (3 - 1)))
  let c ← Model.TM.sample
  let (x, claim) ← Model.TM.sumcheck (Model.polyEvalRust vs c) ((1 <<< layerStep L) + 1) (pt.map some)
  Pure.pure (c, x, claim)

/-- Up to label 851 (`j = 1`) or 937 (`j = 3`): the first `j` children. -/
def chRun (L : ℕ) (vs pt : List E) (j : ℕ) : Model.TM (E × List E × E × List (List E)) := do
  let (c, x, claim) ← scRun L vs pt
  let ch ← childrenRun (1 <<< layerStep L) j
  Pure.pure (c, x, claim, ch)

/-- The children's products. -/
def prods (ch : List (List E)) : List E := ch.map fun c => c.foldl (· * ·) 1

/-- Up to label 1843: the products' check, the grind, `y`. -/
def ysRun (L : ℕ) (vs pt : List E) : Model.TM (E × List E × E × List (List E) × List E) := do
  let (c, x, claim, ch) ← chRun L vs pt 3
  Model.TM.whenChecked (Model.TM.require (claim = Model.polyEvalRust (prods ch) c))
  Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 (layerStep L <<< (if L == layerStep L then 1 else 0))))
  let y ← Model.TM.samples (layerStep L)
  Pure.pure (c, x, claim, ch, y)

/-- **A GKR head** (`GInv`'s `model`): `Gkr0`'s run, then the head `(L, vs, pt, ti)` of the loop. -/
def Head (l : Model.LayoutRust) (t : Model.TState) (w : List E) (b sh ct : E) (tc : Model.TState) (L : ℕ)
    (vs pt : List E) (ti : Model.TState) : Prop :=
  (gkr0Run l).run t = some ((w, b, sh, ct), tc) ∧ (L, vs, pt, ti) ∈ gkrHeads (busDepth l) [sh, sh, ct] [] tc

/-! ## The frame -/

/-- **The function body's write set**: the stack below the entry's `sp0` (the frame, the callee-saved area
included: `Saved` pins it), the allocator's static, the heap outside the entry's blocks `E`, the slot at `res` and
the transcript at `ta`. -/
def VW (env : EnvH) (sp0 res ta : Word) (E : List Hole) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp0.toNat) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat) ∨
    (res.toNat ≤ a.toNat ∧ a.toNat < res.toNat + GenF.Layouts.ResultBusResult.byteSize) ∨
    (ta.toNat ≤ a.toNat ∧ a.toNat < ta.toNat + GenF.Layouts.Transcript.byteSize)

/-- **The callee-saved area** (labels 1 to 13, restored by 254 to 266): `ra` and `s0 .. s11` of the entry. -/
def Saved (sp : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sp + 0x5c8#64) = R0 .x1 ∧ M.getMem (sp + 0x5c0#64) = R0 .x8 ∧ M.getMem (sp + 0x5b8#64) = R0 .x9 ∧
    M.getMem (sp + 0x5b0#64) = R0 .x18 ∧ M.getMem (sp + 0x5a8#64) = R0 .x19 ∧
    M.getMem (sp + 0x5a0#64) = R0 .x20 ∧ M.getMem (sp + 0x598#64) = R0 .x21 ∧ M.getMem (sp + 0x590#64) = R0 .x22 ∧
    M.getMem (sp + 0x588#64) = R0 .x23 ∧ M.getMem (sp + 0x580#64) = R0 .x24 ∧ M.getMem (sp + 0x578#64) = R0 .x25 ∧
    M.getMem (sp + 0x570#64) = R0 .x26 ∧ M.getMem (sp + 0x568#64) = R0 .x27

/-- `es` at `a`, an `E` (two limbs) every 16 bytes. -/
def EsAt (M : MachineState) (a : Word) (es : List E) : Prop :=
  ∀ k (hk : k < es.length), EAtH M (a + BitVec.ofNat 64 (16 * k)) (Model.limbs es[k])

/-- **A `Vec`'s buffer** of `sz`-byte elements at `ptr` of capacity `cap`: none where `cap = 0`. -/
def vBuf (sz : Nat) (ptr : Word) (cap : Nat) : List Hole :=
  if cap = 0 then [] else [{ addr := ptr.toNat, size := alignSize (sz * cap) }]

/-- **A `Vec<E>`'s buffer.** -/
abbrev eBuf (ptr : Word) (cap : Nat) : List Hole := vBuf 16 ptr cap

/-- **The buffers of `n` `Vec<E>`s** at `p`, 24 bytes apart (the GKR layer's children). -/
def childBufs (M : MachineState) (p : Word) (n : Nat) : List Hole :=
  (List.range n).flatMap fun k =>
    eBuf (M.getMem (p + BitVec.ofNat 64 (24 * k + 8))) (M.getMem (p + BitVec.ofNat 64 (24 * k))).toNat

/-- **A `Vec<E>`'s buffer of capacity `cap` holding `n` in use**, 8-aligned; none, and nothing held, where
`cap = 0`. -/
def BufLive (live : List Hole) (ptr : Word) (n cap : Nat) : Prop :=
  (cap = 0 ∧ n = 0) ∨ ((∀ b ∈ eBuf ptr cap, b ∈ live) ∧ n ≤ cap ∧ ptr.toNat % 8 = 0)

/-- The function's stack pointer, from the entry's. -/
abbrev spOf (R0 : Reg → Word) : Word := R0 .x2 - 0x5d0#64

/-- **A `BusLayout` at `a`** owning `bs`, as `BusLayoutPost` leaves it: `busLayoutRust fl bl`'s placements, its
depth, the two capacities. -/
def BusLayoutAtH (M : MachineState) (a : Word) (fl : List Nat) (bl : List BusBlock) (bs : List Hole) : Prop :=
  ∃ bf bt, bs = bf ++ bt ∧
    PVecAtH GenF.Layouts.Placement.byteSize PlacementAtH M (a + BitVec.ofNat 64 GenF.Layouts.BusLayout.framework)
      (Model.busLayoutRust fl bl).framework bf ∧
    PVecAtH GenF.Layouts.Placement.byteSize PlacementAtH M (a + BitVec.ofNat 64 GenF.Layouts.BusLayout.tables)
      (Model.busLayoutRust fl bl).tables bt ∧
    (Model.busLayoutRust fl bl).depth < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.BusLayout.depth) = BitVec.ofNat 64 (Model.busLayoutRust fl bl).depth ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.BusLayout.framework + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 (fl.length + bl.length) ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.BusLayout.tables + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 bl.length

/-- **The three layouts** at `sp + 0x218` (push), `sp + 0x250` (pull), `sp + 0x288` (count), owning `bs`. -/
def LayoutsAt (l : Model.LayoutRust) (sp : Word) (M : MachineState) (bs : List Hole) : Prop :=
  ∃ b0 b1 b2, bs = b0 ++ b1 ++ b2 ∧
    BusLayoutAtH M (sp + 0x218#64) [0, l.logMemory, l.logBytecode] l.push b0 ∧
    BusLayoutAtH M (sp + 0x250#64) [0, l.logMemory, l.logBytecode] l.pull b1 ∧
    BusLayoutAtH M (sp + 0x288#64) [] l.count b2

/-- The layout's `Vec` at `off`'s pointer word, at the entry. -/
abbrev blocksPtr (R0 : Reg → Word) (m0 : MachineState) (off : Nat) : Word :=
  m0.getMem (R0 .x11 + BitVec.ofNat 64 (off + GenF.Layouts.Vec.ptr))

/-- The allocator's static. -/
abbrev allocW (env : EnvH) : Word := BitVec.ofNat 64 env.alloc.heap

/-- **The heap the layouts take** (`busLayoutP` three times), what is spent before the bus grind. -/
def layoutsP (l : Model.LayoutRust) : Nat :=
  busLayoutP (3 + l.push.length) 3 + busLayoutP (3 + l.pull.length) 3 + busLayoutP l.count.length 0

/-- The GKR's budget, `vbbP`'s prefix up to its end. -/
abbrev gkrTop (l : Model.LayoutRust) : Nat :=
  layoutsP l + alignSize (16 * GenF.Layouts.E.byteSize) + alignSize (3 * GenF.Layouts.E.byteSize) + gkrP (busDepth l) 0

/-- **`vbbP`'s prefix split**: the front's budgets are `vbbP`'s first terms. -/
theorem vbbPSplit (l : Model.LayoutRust) (bc : Model.BytecodeRust) : gkrTop l ≤ vbbP l bc := by
  dsimp only [gkrTop, vbbP, layoutsP, busDepth]
  omega

/-! ## The Model's stages after the GKR -/

/-- Up to label 2121: the GKR and, checked, `count ≠ 0`: the weights, `beta`, the count, the point, the tree
values. -/
def memRun (l : Model.LayoutRust) : Model.TM (List E × E × E × List E × List E) := do
  let (w, b) ← wtsRun l
  let (ct, pt, tv) ← Model.verifyGkrRust (busDepth l)
  Model.TM.whenChecked (Model.TM.require (ct ≠ 0))
  Pure.pure (w, b, ct, pt, tv)

/-- **The Model's values from label 2208 on**: the weights, `beta`, the count, the point, the tree values, `memory`,
`memory_final`, `bytecode_final`. -/
structure Mid where
  w : List E
  b : E
  ct : E
  pt : List E
  tv : List E
  mem : List E
  mf : E
  bf : E

/-- Up to label 2208: `memory`, `memory_final`, `bytecode_final`. -/
def finRun (l : Model.LayoutRust) : Model.TM Mid := do
  let (w, b, ct, pt, tv) ← memRun l
  let mem ← Model.TM.nextScalars 2
  let mf ← Model.TM.nextScalar
  let bf ← Model.TM.nextScalar
  Pure.pure ⟨w, b, ct, pt, tv, mem, mf, bf⟩

/-- The four claims. -/
def Mid.claims (l : Model.LayoutRust) (M : Mid) : List ColumnClaim :=
  ([0, 1].map fun c => (⟨c, M.pt.take l.logMemory, M.mem.getD c 0⟩ : ColumnClaim)) ++
    [⟨2, M.pt.take l.logMemory, M.mf⟩, ⟨3, M.pt.take l.logBytecode, M.bf⟩]

/-- `memory_index`. -/
def Mid.mi (l : Model.LayoutRust) (M : Mid) : E := Model.indexMleRust (M.pt.take l.logMemory)

/-- `bytecode_index`. -/
def Mid.bi (l : Model.LayoutRust) (M : Mid) : E := Model.indexMleRust (M.pt.take l.logBytecode)

/-- Up to label 2328: `bytecode_share`. -/
def shareRun (l : Model.LayoutRust) : Model.TM (Mid × E) := do
  let M ← finRun l
  let sh ← Model.TM.nextScalar
  Pure.pure (M, sh)

/-- **The Model's values from label 2403 on**: `Mid`, `bytecode_share`, the bytecode sumcheck's point and claim,
`bytecode_value`. -/
structure Bcv where
  mid : Mid
  sh : E
  slot : List E
  claim : E
  bv : E

/-- Up to label 2403: the bytecode sumcheck and `bytecode_value`. -/
def bvRun (l : Model.LayoutRust) : Model.TM Bcv := do
  let (M, sh) ← shareRun l
  let (slot, claim) ← Model.TM.sumcheck sh 3 (List.replicate 4 none)
  let bv ← Model.TM.nextScalar
  Pure.pure ⟨M, sh, slot, claim, bv⟩

/-- `bytecode_point`. -/
def Bcv.bpoint (l : Model.LayoutRust) (V : Bcv) : List E := V.mid.pt.take l.logBytecode ++ V.slot

/-- Up to label 2668: the bytecode checks, where checked. -/
def chkdRun (l : Model.LayoutRust) (bc : Model.BytecodeRust) : Model.TM Bcv := do
  let V ← bvRun l
  Model.TM.whenChecked (do
    let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust V.slot) V.mid.w)
    Model.TM.require (V.claim = d * V.bv)
    let v ← Model.TM.ofOption (Model.evaluateRust bc (V.bpoint l))
    Model.TM.require (v = V.bv))
  Pure.pure V

/-- The push side's fingerprints. -/
def Bcv.fp0 (l : Model.LayoutRust) (V : Bcv) : Option (List E) :=
  Model.frameworkRust V.mid.w V.mid.mem (V.mid.mi l) (V.mid.bi l) V.sh (Model.gpowRust 0) 1 1

/-- The pull side's fingerprints. -/
def Bcv.fp1 (l : Model.LayoutRust) (V : Bcv) : Option (List E) :=
  Model.frameworkRust V.mid.w V.mid.mem (V.mid.mi l) (V.mid.bi l) V.sh
    (Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) V.mid.mf V.mid.bf

/-- The framework's rows. -/
abbrev fwRows (l : Model.LayoutRust) : List Nat := [0, l.logMemory, l.logBytecode]

/-- Side `k`'s blocks: push, pull, count. -/
def sideBlocks (l : Model.LayoutRust) : Nat → List BusBlock
  | 0 => l.push
  | 1 => l.pull
  | _ => l.count

/-- **Side `k`'s arguments** (`sideRust`'s): its blocks, its layout, its fingerprints, its weights, its `beta`. -/
def sideArgs (l : Model.LayoutRust) (w : List E) (b : E) (fp0 fp1 : List E) :
    Nat → List BusBlock × Model.BusLayoutRust × List E × List E × E
  | 0 => (l.push, Model.busLayoutRust (fwRows l) l.push, fp0, w, b)
  | 1 => (l.pull, Model.busLayoutRust (fwRows l) l.pull, fp1, w, b)
  | _ => (l.count, Model.busLayoutRust [] l.count, [], [1], 0)

/-- The forms before the sides: three empty forms a table. -/
def forms0 (l : Model.LayoutRust) : List (List Form) := List.replicate l.tables.length (List.replicate 3 ({} : Form))

/-- **The forms and their terms' capacities before side `k`** (`blockStep` over the blocks of the sides before). -/
def fcAt (l : Model.LayoutRust) (k : Nat) : List (List Form) × List (List Nat) :=
  (List.range k).foldl (fun fc s => (sideBlocks l s).foldl (blockStep s) fc)
    (forms0 l, List.replicate l.tables.length (List.replicate 3 0))

/-- **The forms and the totals after `k` sides.** -/
def sidesTo (l : Model.LayoutRust) (pt tv w : List E) (b : E) (fp0 fp1 : List E) :
    Nat → Option (List (List Form) × List E)
  | 0 => some (forms0 l, [])
  | k + 1 => do
    let (f, ts) ← sidesTo l pt tv w b fp0 fp1 k
    let (bl, L, fp, sw, sb) := sideArgs l w b fp0 fp1 k
    let (f', tot) ← Model.sideRust l.tables pt tv f k bl L fp sw sb
    Pure.pure (f', ts ++ [tot])

/-- **A side's selectors and known part.** -/
structure SideVals where
  fsel : List E
  tsel : List E
  known : E

/-- A side's selectors and known part, as `sideRust` computes them. -/
def sideVals (pt : List E) (L : Model.BusLayoutRust) (fp : List E) (sb : E) : Option SideVals := do
  let fsel ← L.framework.mapM (·.eqAbove pt)
  let tsel ← L.tables.mapM (·.eqAbove pt)
  let known ← Model.dotRust fsel (fp.map (sb + ·))
  Pure.pure ⟨fsel, tsel, known⟩

/-- **The block loop after `j` blocks** of side `k` from the forms `f`: the forms and the partial total. -/
def blocksTo (l : Model.LayoutRust) (pt : List E) (k : Nat) (sw : List E) (sb : E) (S : SideVals) (bl : List BusBlock)
    (f : List (List Form)) (j : Nat) : List (List Form) × E :=
  ((S.tsel.zip bl).take j).foldl (Model.sideStepRust l.tables pt k sw sb) (f, 0)

/-- **`vbbP`'s parts** in the order the code spends them: the layouts, the weights, the values, the GKR, `memory`,
the memory points, the claims, the points, the bytecode sumcheck, `bytecode_point`, the checks, the fingerprints, the
forms' row and rows, the three sides. -/
def vbbParts (l : Model.LayoutRust) (bc : Model.BytecodeRust) : List Nat :=
  let d := busDepth l
  let e := GenF.Layouts.E.byteSize
  [layoutsP l, alignSize (16 * e), alignSize (3 * e), gkrP d 0, collectP 2, 2 * allocP (e * l.logMemory),
    alignSize (2 * GenF.Layouts.ColumnClaim.byteSize), alignSize (4 * GenF.Layouts.ColumnClaim.byteSize),
    allocP (e * l.logMemory), allocP (e * l.logBytecode), sumcheckP 3 4, allocP (e * (l.logBytecode + 4)),
    eqKernelP 4, evaluateP bc (l.logBytecode + 4), 2 * alignSize (3 * e), alignSize (3 * GenF.Layouts.Form.byteSize),
    fromElemFormsP l.tables.length 3, sideP 0 3 d (fcAt l 0) l.push, sideP 1 3 d (fcAt l 1) l.pull,
    sideP 2 0 d (fcAt l 2) l.count]

/-- The first `k` parts. -/
def spentTo (l : Model.LayoutRust) (bc : Model.BytecodeRust) (k : Nat) : Nat := ((vbbParts l bc).take k).sum

/-- **The GKR's budget is `spentTo`'s first four parts** (`GkrOut` to `Mem`). -/
theorem spentTo_four (l : Model.LayoutRust) (bc : Model.BytecodeRust) : spentTo l bc 4 = gkrTop l := by
  simp only [spentTo, vbbParts, gkrTop, layoutsP, List.take, List.sum_cons, List.sum_nil]
  omega

/-- **All of `vbbParts` is `vbbP`** (`OkOut` to the `Post`). -/
theorem spentTo_twenty (l : Model.LayoutRust) (bc : Model.BytecodeRust) : spentTo l bc 20 ≤ vbbP l bc := by
  have h1 : fcAt l 1 = l.push.foldl (blockStep 0) (forms0 l, List.replicate l.tables.length (List.replicate 3 0)) := by
    simp [fcAt, sideBlocks]
  have h2 : fcAt l 2 = l.pull.foldl (blockStep 1) (fcAt l 1) := by
    simp [fcAt, sideBlocks, List.range_succ]
  have h0 : fcAt l 0 = (forms0 l, List.replicate l.tables.length (List.replicate 3 0)) := by simp [fcAt]
  simp only [spentTo, vbbParts, vbbP, List.take, List.sum_cons, List.sum_nil, h2, h1, h0, forms0, layoutsP,
    busDepth]
  omega

/-! ## The cuts -/

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **What every cut keeps**: the stack pointer, the write set since the entry, the callee-saved area, the
transcript's proof. -/
structure Fr : Prop where
  sp : regs .x2 = spOf R0
  frame : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 m
  saved : Saved (spOf R0) R0 m
  proof : proofAddr m (R0 .x12) = proofAddr m0 (R0 .x12)

/-- **What every `Err` cut keeps**: `Fr` but the transcript's proof, which a callee's `Err` post does not keep and
no `Err` path reads. -/
structure FrE : Prop where
  sp : regs .x2 = spOf R0
  frame : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 m
  saved : Saved (spOf R0) R0 m

theorem Fr.toFrE {env live0 R0 m0 regs m} (h : Fr env live0 R0 m0 regs m) : FrE env live0 R0 m0 regs m :=
  ⟨h.sp, h.frame, h.saved⟩

/-- **The heap at a cut**: the live set the entry's and `own` (the function's blocks, named by the cut), the
allocator in memory, and (`budget`, apart for `BoolVerdict` alone) the top within `spent` of the entry's `τ0`. -/
structure HeapAt (own : List Hole) (spent : Nat) : Prop where
  perm : live.Perm (own ++ live0)
  allocator : ∃ τ, HeapPre env.alloc live [] τ m
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧ τ ≤ τ0 + spent

/-- **The layout's six words in registers** (labels 19 to 41), as `Grd` and `Wts` keep them. -/
structure LayoutRegs : Prop where
  pushPtr : regs .x21 = blocksPtr R0 m0 GenF.Layouts.Layout.push
  pushLen : regs .x19 = BitVec.ofNat 64 l.push.length
  pullPtr : regs .x20 = blocksPtr R0 m0 GenF.Layouts.Layout.pull
  pullLen : regs .x18 = BitVec.ofNat 64 l.pull.length
  countPtr : regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count
  countLen : regs .x22 = BitVec.ofNat 64 l.count.length

/-- **`Grd`, label 71**: after the bus grind, at `tg`; the layouts owning `bL`. -/
structure Grd (bL : List Hole) (tg : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : regs .x23 = BitVec.ofNat 64 l.logMemory
  lb : regs .x8 = BitVec.ofNat 64 l.logBytecode
  alloc : regs .x26 = allocW env
  words : LayoutRegs l R0 m0 regs
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m bL (layoutsP l)
  transcript : TranscriptAtH env m (R0 .x12) tg bs
  model : (grdRun l).run t = some ((), tg)

/-- The weights' `Vec` at `sp + 0x2c0`, capacity 16, 8-aligned, owning `wb`. -/
def WeightsAt (w : List E) (wb : List Hole) : Prop :=
  EVecAtH m (spOf R0 + 0x2c0#64) (w.map Model.limbs) wb ∧ m.getMem (spOf R0 + 0x2c0#64) = 16#64 ∧
    (m.getMem (spOf R0 + 0x2c8#64)).toNat % 8 = 0

/-- **`Wts`, label 534**: after the weights `w` (owning `wb`) and `beta` (`b`), at `tw`. -/
structure Wts (bL wb : List Hole) (w : List E) (b : E) (tw : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  alloc : regs .x26 = allocW env ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  words : LayoutRegs l R0 m0 regs
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  beta : (regs .x14, regs .x15) = Model.limbs b
  weights : WeightsAt R0 m w wb
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (bL ++ wb) (layoutsP l + alignSize (16 * GenF.Layouts.E.byteSize))
  transcript : TranscriptAtH env m (R0 .x12) tw bs
  model : (wtsRun l).run t = some ((w, b), tw)

/-- What every GKR cut keeps in the frame: the transcript's address, the slot's, the layout's, the two logs, `beta`,
the weights (owning `wb`), the layouts (owning `bL`), the allocator's static (`x26`, `sp + 0x150`), the push words
(`x21`, `x19`), the pull and count lengths (`sp + 0x108`, `sp + 0xd0`). -/
structure GkrSlots (bL wb : List Hole) (w : List E) (b : E) : Prop where
  ta : m.getMem (spOf R0 + 0x160#64) = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  beta : (m.getMem (spOf R0 + 0xf8#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs b
  weights : WeightsAt R0 m w wb
  layouts : LayoutsAt l (spOf R0) m bL
  alloc : regs .x26 = allocW env ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  push : regs .x21 = blocksPtr R0 m0 GenF.Layouts.Layout.push ∧ regs .x19 = BitVec.ofNat 64 l.push.length
  lens : m.getMem (spOf R0 + 0x108#64) = BitVec.ofNat 64 l.pull.length ∧
    m.getMem (spOf R0 + 0xd0#64) = BitVec.ofNat 64 l.count.length

/-- **`Gkr0`, label 619**: after `shared` (`sh`) and `count` (`ct`), at `tc`. -/
structure Gkr0 (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : GkrSlots env l R0 m0 regs m bL wb w b
  ptrs : regs .x20 = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧ regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  shared : (regs .x8, regs .x9) = Model.limbs sh
  count : (regs .x15, regs .x16) = Model.limbs ct ∧
    (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  heap : HeapAt env live0 τ0 live m (bL ++ wb) (layoutsP l + alignSize (16 * GenF.Layouts.E.byteSize))
  transcript : TranscriptAtH env m (R0 .x12) tc bs
  model : (gkr0Run l).run t = some ((w, b, sh, ct), tc)

/-- **The loop's constants** (stored 652 to 685 before the loop, read in its body): the bit-count masks of the
grind's numerator and the `capacity_overflow` bound at `sp + 0xd8` (tested at 710 to 713). -/
structure GkrConsts : Prop where
  c48 : m.getMem (spOf R0 + 0x48#64) = 0x11111111#64
  c50 : m.getMem (spOf R0 + 0x50#64) = 0x22222222#64
  c58 : m.getMem (spOf R0 + 0x58#64) = 0x44444444#64
  c60 : m.getMem (spOf R0 + 0x60#64) = 0xffffffffaaaaaaab#64
  c168 : m.getMem (spOf R0 + 0x168#64) = 0x55555555#64
  c170 : m.getMem (spOf R0 + 0x170#64) = 0x33333333#64
  c178 : m.getMem (spOf R0 + 0x178#64) = 0x0f0f0f0f#64
  c1d0 : m.getMem (spOf R0 + 0x1d0#64) = 0xff000000#64
  c1d8 : m.getMem (spOf R0 + 0x1d8#64) = 0xff00#64
  bound : m.getMem (spOf R0 + 0xd8#64) = 0x0555555555555555#64

/-- **`GInv`, label 686**: the loop's head at layer `L > 0` with `vs` (at `x13`, three, capacity `x10`) and
`pt` (at `sp + 0x120`, capacity `sp + 0xc0` equal to its length, also in `x8`), at `ti`: a head of the Model's
loop from `Gkr0`'s. The transcript in `x9`; the pull and count pointers at `sp + 0x98`, `sp + 0x90`. Its part's
transcript steps use T's `TranscriptStep` lemmas (`nextScalar_cursor`, `nextScalar_push`,
`TranscriptAtH.sample_take`, `.sample_squeeze`, `Model.samples_snoc`; open dependency on T3). -/
structure GInv (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : GkrSlots env l R0 m0 regs m bL wb w b
  consts : GkrConsts R0 m
  ptrs : m.getMem (spOf R0 + 0x98#64) = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧
    m.getMem (spOf R0 + 0x90#64) = blocksPtr R0 m0 GenF.Layouts.Layout.count
  tr : regs .x9 = R0 .x12
  count : (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  layer : regs .x12 = BitVec.ofNat 64 L
  values_len : regs .x11 = 3#64 ∧ vs.length = 3
  values : BufLive live (regs .x13) 3 (regs .x10).toNat ∧ EsAt m (regs .x13) vs
  point_len : regs .x8 = BitVec.ofNat 64 pt.length
  point : BufLive live (m.getMem (spOf R0 + 0x120#64)) pt.length (m.getMem (spOf R0 + 0xc0#64)).toNat ∧
    EsAt m (m.getMem (spOf R0 + 0x120#64)) pt
  point_cap : m.getMem (spOf R0 + 0xc0#64) = BitVec.ofNat 64 pt.length
  perm : live.Perm (bL ++ wb ++ eBuf (regs .x13) (regs .x10).toNat ++
    eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++ live0)
  allocator : ∃ τ, HeapPre env.alloc live [] τ m
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧ τ + gkrP L pt.length ≤ τ0 + gkrTop l
  transcript : TranscriptAtH env m (R0 .x12) ti bs
  model : (gkr0Run l).run t = some ((w, b, sh, ct), tc) ∧
    (L, vs, pt, ti) ∈ gkrHeads (busDepth l) [sh, sh, ct] [] tc

/-- **`GkrOut`, label 2071**: the loop done with `vs` (at `x23`, three, capacity `x18`) and `pt` (at
`sp + 0x120`, capacity `sp + 0xc0` equal to its length, also in `x8`), at `tg`: `Model.gkrLoopRust`'s value. The
transcript in `x9`, the pull and count pointers in `x20`, `x24`. -/
structure GkrOut (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (vs pt : List E)
    (tg : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : GkrSlots env l R0 m0 regs m bL wb w b
  ptrs : regs .x20 = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧ regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count
  tr : regs .x9 = R0 .x12
  count : (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  point_len : regs .x8 = BitVec.ofNat 64 pt.length
  point : BufLive live (m.getMem (spOf R0 + 0x120#64)) pt.length (m.getMem (spOf R0 + 0xc0#64)).toNat ∧
    EsAt m (m.getMem (spOf R0 + 0x120#64)) pt
  point_cap : m.getMem (spOf R0 + 0xc0#64) = BitVec.ofNat 64 pt.length
  values_len : regs .x11 = 3#64 ∧ vs.length = 3
  values : BufLive live (regs .x23) 3 (regs .x18).toNat ∧ EsAt m (regs .x23) vs
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ eBuf (regs .x23) (regs .x18).toNat ++
    eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat) (gkrTop l)
  transcript : TranscriptAtH env m (R0 .x12) tg bs
  model : (gkr0Run l).run t = some ((w, b, sh, ct), tc) ∧
    (Model.gkrLoopRust (busDepth l) [sh, sh, ct] []).run tc = some ((vs, pt), tg)

/-! ## The front's interior

The sample loop's duplexes and the GKR layer's parts. A layer's cuts keep `LSlots` (the GKR's frame words, with
`res`, `la`, the allocator and the push words where the cut has them, the loop's constants, the layer's values, point
and equalities) and `LHeap` (the live set; the top within `GInv`'s budget raised by what the layer's parts so far
charge, `layerSpent`). The products' straight-line parts inside the loop at 1013 (B15 to B18) have no cut: they are
open. -/

/-- **`Smp k`, labels 269, 284, 380, 476** (`k = 0, 1, 7, 13`): the weights' samples before a duplex: the buffer at
`x8` (capacity 16) holding the first `k` (`ws`), at `tk`, the ground challenge's tag `None`. -/
structure Smp (bL : List Hole) (k : Nat) (ws : List E) (tk : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  alloc : regs .x26 = allocW env ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  words : LayoutRegs l R0 m0 regs
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  one : k ≠ 0 ∨ regs .x23 = 1#64
  buf : (regs .x8).toNat % 8 = 0
  weights : EsAt m (regs .x8) ws ∧ ws.length = k
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (bL ++ eBuf (regs .x8) 16) (layoutsP l + alignSize (16 * GenF.Layouts.E.byteSize))
  transcript : TranscriptAtH env m (R0 .x12) tk bs
  empty : m.getMem (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset) =
    BitVec.ofNat 64 GenF.Layouts.OptionE.None.tag
  model : (do grdRun l; Model.TM.samples k).run t = some (ws, tk)

/-- **What a layer's cuts keep in the frame**: `GkrSlots`' words with `res`, `la`, the allocator, the push pointer
and length at `hres`, `hla`, `hal`, `hpp`, `hpn`; the constants; the pull and count pointers; `count`; the layer `L`
at `sp + 0x158` (its parity at `sp + 0x78`); `vs` at `sp + 0xb0` (capacity `sp + 0xb8`); `pt` at `sp + 0x120`
(capacity `sp + 0xc0`); the equalities (`pt.map some`, 24 bytes each) at `eqp`, their length at `sp + 0x80` and
`sp + 0x88`; the combiner's low limb at `sp + 0xa0`. -/
structure LSlots (bL wb : List Hole) (w : List E) (b ct : E) (L : Nat) (vs pt : List E) (eqp : Word) (c : E)
    (hres hla hal hpp hpn : Word) : Prop where
  ta : m.getMem (spOf R0 + 0x160#64) = R0 .x12
  res : hres = R0 .x10
  la : hla = R0 .x11
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  beta : (m.getMem (spOf R0 + 0xf8#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs b
  weights : WeightsAt R0 m w wb
  layouts : LayoutsAt l (spOf R0) m bL
  alloc : hal = allocW env ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  push : hpp = blocksPtr R0 m0 GenF.Layouts.Layout.push ∧ hpn = BitVec.ofNat 64 l.push.length
  lens : m.getMem (spOf R0 + 0x108#64) = BitVec.ofNat 64 l.pull.length ∧
    m.getMem (spOf R0 + 0xd0#64) = BitVec.ofNat 64 l.count.length
  consts : GkrConsts R0 m
  ptrs : m.getMem (spOf R0 + 0x98#64) = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧
    m.getMem (spOf R0 + 0x90#64) = blocksPtr R0 m0 GenF.Layouts.Layout.count
  count : (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  layer : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 L ∧ m.getMem (spOf R0 + 0x78#64) = BitVec.ofNat 64 (L % 2)
  values : BufLive live (m.getMem (spOf R0 + 0xb0#64)) 3 (m.getMem (spOf R0 + 0xb8#64)).toNat ∧
    EsAt m (m.getMem (spOf R0 + 0xb0#64)) vs
  point : BufLive live (m.getMem (spOf R0 + 0x120#64)) pt.length (m.getMem (spOf R0 + 0xc0#64)).toNat ∧
    EsAt m (m.getMem (spOf R0 + 0x120#64)) pt
  eqs : m.getMem (spOf R0 + 0x80#64) = BitVec.ofNat 64 pt.length ∧
    m.getMem (spOf R0 + 0x88#64) = BitVec.ofNat 64 pt.length ∧ eqp.toNat % 8 = 0 ∧
    (∀ h ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length, h ∈ live) ∧
    ∀ k (hk : k < pt.length), OptEAtH m (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k]))
  comb_lo : m.getMem (spOf R0 + 0xa0#64) = (Model.limbs c).1

/-- The blocks `LSlots` names: the layouts', the weights', the values', the point's, the equalities'. -/
def lOwn (bL wb : List Hole) (M : MachineState) (sp eqp : Word) (plen : Nat) : List Hole :=
  bL ++ wb ++ eBuf (M.getMem (sp + 0xb0#64)) (M.getMem (sp + 0xb8#64)).toNat ++
    eBuf (M.getMem (sp + 0x120#64)) (M.getMem (sp + 0xc0#64)).toNat ++ vBuf GenF.Layouts.OptionE.byteSize eqp plen

/-- **A layer's heap**: the live set the entry's and `own`; the allocator; the top within `GInv`'s at layer `L` with
a point of `plen`, raised by `spent` (`layerSpent`: what the layer has used so far). -/
structure LHeap (own : List Hole) (L plen spent : Nat) : Prop where
  perm : live.Perm (own ++ live0)
  allocator : ∃ τ, HeapPre env.alloc live [] τ m
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧ τ + gkrP L plen ≤ τ0 + gkrTop l + spent

/-- **`layerP`'s summands** in the order the layer allocates: the equalities, the sumcheck, the first child's
growth (775), the children's `Vec` (854), the other two children's growth, the products, `y`, the values (with
`multilinear_eval`'s three transients), the new point. -/
def layerParts (L plen : Nat) : List Nat :=
  let st := layerStep L
  [allocP (GenF.Layouts.OptionE.byteSize * plen), sumcheckP (2 ^ st + 1) plen,
    collectP (2 ^ st), alignSize (4 * GenF.Layouts.Vec.byteSize), collectP (2 ^ st), collectP (2 ^ st),
    alignSize (3 * GenF.Layouts.E.byteSize), allocP (GenF.Layouts.E.byteSize * st),
    alignSize (4 * GenF.Layouts.E.byteSize), allocP (GenF.Layouts.E.byteSize * 2 ^ st),
    allocP (GenF.Layouts.E.byteSize * 2 ^ st), allocP (GenF.Layouts.E.byteSize * 2 ^ st),
    allocP (GenF.Layouts.E.byteSize * (st + plen))]

/-- What layer `L`'s first `k` parts (`layerParts`) have charged. -/
abbrev layerSpent (L plen k : Nat) : Nat := ((layerParts L plen).take k).sum

theorem layerParts_sum (L plen : Nat) : (layerParts L plen).sum = layerP L plen := by
  simp only [layerParts, layerP, layerStep, List.sum_cons, List.sum_nil]; omega

/-- The sumcheck's `x` at `sp + 0xe0` (capacity and length `|pt|`, the capacity at `sp + 0xa8`). -/
def XAt (pt x : List E) : Prop :=
  m.getMem (spOf R0 + 0xa8#64) = BitVec.ofNat 64 pt.length ∧
    BufLive live (m.getMem (spOf R0 + 0xe0#64)) pt.length pt.length ∧ EsAt m (m.getMem (spOf R0 + 0xe0#64)) x

/-- **The children `ch`** at `sp + 0x148` (`Vec<Vec<E>>`, three, capacity `sp + 0x70`, its count at `sp + 0xc8`),
each `n` scalars. -/
def ChildrenAt (n : Nat) (ch : List (List E)) : Prop :=
  m.getMem (spOf R0 + 0xc8#64) = 3#64 ∧ 3 ≤ (m.getMem (spOf R0 + 0x70#64)).toNat ∧
    (m.getMem (spOf R0 + 0x148#64)).toNat % 8 = 0 ∧ ch.length = 3 ∧
    ∀ j (hj : j < ch.length), let a := m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j)
      m.getMem (a + 16#64) = BitVec.ofNat 64 n ∧ ch[j].length = n ∧
        BufLive live (m.getMem (a + 8#64)) n (m.getMem a).toNat ∧ EsAt m (m.getMem (a + 8#64)) ch[j]

/-- The children's blocks: their buffers and the outer one. -/
def chOwn (M : MachineState) (sp : Word) : List Hole :=
  childBufs M (M.getMem (sp + 0x148#64)) 3 ++
    vBuf GenF.Layouts.Vec.byteSize (M.getMem (sp + 0x148#64)) (M.getMem (sp + 0x70#64)).toNat

/-- **`Sc`, label 766**: after the layer's combiner `c` and sumcheck, at `ts`: its result at `sp + 0x3c0` (`x`,
capacity and length `|pt|`, then the claim), the equalities at `x18`, the combiner's high limb in `x22`, the
transcript in `x8`. -/
structure Sc (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) (c : E) (xs : List E) (cl : E) (ts : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : LSlots env l R0 m0 live m bL wb w b ct L vs pt (regs .x18) c (regs .x25) (regs .x27) (regs .x26)
    (regs .x21) (regs .x19)
  tr : regs .x8 = R0 .x12
  comb_hi : regs .x22 = (Model.limbs c).2
  x : m.getMem (spOf R0 + 0x3c0#64) = BitVec.ofNat 64 pt.length ∧
    m.getMem (spOf R0 + 0x3d0#64) = BitVec.ofNat 64 pt.length ∧ xs.length = pt.length ∧
    BufLive live (m.getMem (spOf R0 + 0x3c8#64)) pt.length pt.length ∧ EsAt m (m.getMem (spOf R0 + 0x3c8#64)) xs ∧
    regs .x16 = m.getMem (spOf R0 + 0x3c8#64) ∧ m.getMem (spOf R0 + 0xa8#64) = BitVec.ofNat 64 pt.length
  claim : (m.getMem (spOf R0 + 0x3d8#64), m.getMem (spOf R0 + 0x3e0#64)) = Model.limbs cl
  held : regs .x23 = BitVec.ofNat 64 (2 ^ layerStep L) ∧ regs .x24 = -1#64
  heap : LHeap env l live0 τ0 live m (lOwn bL wb m (spOf R0) (regs .x18) pt.length ++
    eBuf (m.getMem (spOf R0 + 0x3c8#64)) pt.length) L pt.length (layerSpent L pt.length 2)
  transcript : TranscriptAtH env m (R0 .x12) ts bs
  model : Head l t w b sh ct tc L vs pt ti ∧ (scRun L vs pt).run ti = some ((c, xs, cl), ts)

/-- **`Ch1`, label 851**: the first child `ch0` pulled, at `t1`: at `sp + 0x3c0` (`2 ^ step` scalars, the collected
capacity), its pointer also at `sp + 0x148`, the count `1` at `sp + 0xc8`; the claim at `sp + 0x28`, `x20`, the
combiner's high limb at `sp + 0x30`. -/
structure Ch1 (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) (c : E) (xs : List E) (cl : E) (ch0 : List E) (t1 : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : LSlots env l R0 m0 live m bL wb w b ct L vs pt (m.getMem (spOf R0 + 0x40#64)) c (regs .x25)
    (regs .x27) (regs .x26) (regs .x21) (m.getMem (spOf R0 + 0x38#64))
  x : XAt R0 live m pt xs
  comb_hi : m.getMem (spOf R0 + 0x30#64) = (Model.limbs c).2
  claim : (m.getMem (spOf R0 + 0x28#64), regs .x20) = Model.limbs cl
  child : m.getMem (spOf R0 + 0x3c0#64) = BitVec.ofNat 64 (collectCap (2 ^ layerStep L)) ∧
    m.getMem (spOf R0 + 0x3d0#64) = BitVec.ofNat 64 (2 ^ layerStep L) ∧
    m.getMem (spOf R0 + 0x3c8#64) = m.getMem (spOf R0 + 0x148#64) ∧ ch0.length = 2 ^ layerStep L ∧
    BufLive live (m.getMem (spOf R0 + 0x148#64)) (2 ^ layerStep L) (collectCap (2 ^ layerStep L)) ∧
    EsAt m (m.getMem (spOf R0 + 0x148#64)) ch0
  n : regs .x24 = BitVec.ofNat 64 (2 ^ layerStep L) ∧ m.getMem (spOf R0 + 0xc8#64) = 1#64
  held : regs .x8 = 1#64 ∧ regs .x9 = BitVec.ofNat 64 (2 ^ layerStep L) ∧
    regs .x18 = BitVec.ofNat 64 (collectCap (2 ^ layerStep L)) ∧ regs .x19 = 0#64 ∧ regs .x22 = -1#64 ∧
    regs .x23 = (Model.limbs c).1
  heap : LHeap env l live0 τ0 live m (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
    eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++
    eBuf (m.getMem (spOf R0 + 0x148#64)) (collectCap (2 ^ layerStep L))) L pt.length (layerSpent L pt.length 3)
  transcript : TranscriptAtH env m (R0 .x12) t1 bs
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt 1).run ti = some ((c, xs, cl, [ch0]), t1)

/-- **`Chk`, label 937**: the three children `ch` pulled, at `t3`. -/
structure Chk (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (t3 : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : LSlots env l R0 m0 live m bL wb w b ct L vs pt (m.getMem (spOf R0 + 0x40#64)) c (regs .x25)
    (regs .x27) (regs .x26) (regs .x21) (regs .x19)
  x : XAt R0 live m pt xs
  comb_hi : m.getMem (spOf R0 + 0x30#64) = (Model.limbs c).2
  claim : (m.getMem (spOf R0 + 0x28#64), regs .x20) = Model.limbs cl
  children : ChildrenAt R0 live m (2 ^ layerStep L) ch
  held : regs .x22 = 3#64 ∧ regs .x23 = (Model.limbs c).1 ∧ regs .x24 = -1#64
  heap : LHeap env l live0 τ0 live m (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
    eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0)) L pt.length (layerSpent L pt.length 6)
  transcript : TranscriptAtH env m (R0 .x12) t3 bs
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt 3).run ti = some ((c, xs, cl, ch), t3)

/-- The frame words of the products' cuts: `res`, `la`, the allocator, the push pointer and length spilled to
`sp + 0x10`, `0x8`, `0x68`, `0x18`, `0x38`. -/
abbrev memSlots (bL wb : List Hole) (w : List E) (b ct : E) (L : Nat) (vs pt : List E) (c : E) : Prop :=
  LSlots env l R0 m0 live m bL wb w b ct L vs pt (m.getMem (spOf R0 + 0x40#64)) c (m.getMem (spOf R0 + 0x10#64))
    (m.getMem (spOf R0 + 0x8#64)) (m.getMem (spOf R0 + 0x68#64)) (m.getMem (spOf R0 + 0x18#64))
    (m.getMem (spOf R0 + 0x38#64))

/-- The carry-less product's masks at `Prod`, each in a register and a frame slot, and the byte masks in `x20`,
`x25` (also at `sp + 0x1d0`, `sp + 0x1d8`) and `x21`. -/
def ProdMasks : Prop :=
  regs .x23 = 0x1111111111111111#64 ∧ m.getMem (spOf R0 + 0x1e0#64) = 0x1111111111111111#64 ∧
    regs .x22 = 0x2222222222222222#64 ∧ m.getMem (spOf R0 + 0x1e8#64) = 0x2222222222222222#64 ∧
    regs .x19 = 0x4444444444444444#64 ∧ m.getMem (spOf R0 + 0x1f8#64) = 0x4444444444444444#64 ∧
    regs .x8 = 0x8888888888888888#64 ∧ m.getMem (spOf R0 + 0x1f0#64) = 0x8888888888888888#64 ∧
    regs .x20 = m.getMem (spOf R0 + 0x1d0#64) ∧ regs .x25 = m.getMem (spOf R0 + 0x1d8#64) ∧
    regs .x21 = 0xff0000#64

/-- **`Prod c k`, label 1013** (`j < 3`, `k < 2 ^ step`, checked mode): the products' loop at child `j`, scalar
`k`: the first `j` products at `sp + 0x110` (capacity three), the running product of `ch[j]`'s first `k` in `x5`,
`x28`; the claim at `sp + 0x28`, `sp + 0x20`. -/
structure Prod (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (t3 : Model.TState) (j k : Nat) :
    Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : memSlots env l R0 m0 live m bL wb w b ct L vs pt c
  x : XAt R0 live m pt xs
  comb_hi : m.getMem (spOf R0 + 0x30#64) = (Model.limbs c).2
  claim : (m.getMem (spOf R0 + 0x28#64), m.getMem (spOf R0 + 0x20#64)) = Model.limbs cl
  children : ChildrenAt R0 live m (2 ^ layerStep L) ch
  products : m.getMem (spOf R0 + 0x118#64) = 3#64 ∧ (m.getMem (spOf R0 + 0x110#64)).toNat % 8 = 0 ∧
    EsAt m (m.getMem (spOf R0 + 0x110#64)) (prods (ch.take j))
  acc : (regs .x5, regs .x28) = Model.limbs (((ch.getD j []).take k).foldl (· * ·) 1)
  cursor : let a := m.getMem (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64)
    regs .x12 = a + BitVec.ofNat 64 (16 * k + 8) ∧
      m.getMem (spOf R0 + 0x180#64) = a + BitVec.ofNat 64 (16 * 2 ^ layerStep L + 8) ∧
      m.getMem (spOf R0 + 0x140#64) = BitVec.ofNat 64 j ∧ m.getMem (spOf R0 + 0x138#64) = BitVec.ofNat 64 (16 * j)
  masks : ProdMasks R0 regs m
  heap : LHeap env l live0 τ0 live m (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
    eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf (m.getMem (spOf R0 + 0x110#64)) 3) L
    pt.length (layerSpent L pt.length 7)
  transcript : TranscriptAtH env m (R0 .x12) t3 bs
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt 3).run ti = some ((c, xs, cl, ch), t3) ∧
    t3.checked = true ∧ j < 3 ∧ k < 2 ^ layerStep L

/-- **`Prods`, label 1778**: the three products at `x18` (`x9 = 3`, also at `sp + 0x110`). -/
structure Prods (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (t3 : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : memSlots env l R0 m0 live m bL wb w b ct L vs pt c
  x : XAt R0 live m pt xs
  comb_hi : m.getMem (spOf R0 + 0x30#64) = (Model.limbs c).2
  claim : (m.getMem (spOf R0 + 0x28#64), m.getMem (spOf R0 + 0x20#64)) = Model.limbs cl
  children : ChildrenAt R0 live m (2 ^ layerStep L) ch
  products : regs .x9 = 3#64 ∧ regs .x18 = m.getMem (spOf R0 + 0x110#64) ∧ BufLive live (regs .x18) 3 3 ∧
    EsAt m (regs .x18) (prods ch)
  heap : LHeap env l live0 τ0 live m (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
    eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf (regs .x18) 3) L pt.length
    (layerSpent L pt.length 7)
  transcript : TranscriptAtH env m (R0 .x12) t3 bs
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt 3).run ti = some ((c, xs, cl, ch), t3) ∧
    t3.checked = true

/-- **`Ys`, label 1843**: `y` sampled, at `ty`: at `x9` (`step` of them; `16 step` at `sp + 0x1f0`, `step` at
`sp + 0x1f8`). -/
structure Ys (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (ys : List E) (ty : Model.TState) :
    Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : LSlots env l R0 m0 live m bL wb w b ct L vs pt (m.getMem (spOf R0 + 0x40#64)) c (regs .x25)
    (regs .x27) (regs .x26) (regs .x21) (regs .x19)
  x : XAt R0 live m pt xs
  children : ChildrenAt R0 live m (2 ^ layerStep L) ch
  y : m.getMem (spOf R0 + 0x1f8#64) = BitVec.ofNat 64 (layerStep L) ∧
    m.getMem (spOf R0 + 0x1f0#64) = BitVec.ofNat 64 (16 * layerStep L) ∧ ys.length = layerStep L ∧
    BufLive live (regs .x9) (layerStep L) (layerStep L) ∧ EsAt m (regs .x9) ys
  n : regs .x22 = 3#64
  heap : LHeap env l live0 τ0 live m (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
    eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf (regs .x9) (layerStep L)) L
    pt.length (layerSpent L pt.length 8)
  transcript : TranscriptAtH env m (R0 .x12) ty bs
  model : Head l t w b sh ct tc L vs pt ti ∧ (ysRun L vs pt).run ti = some ((c, xs, cl, ch, ys), ty)

/-- **`Vals`, label 1946**: the layer's new values `vs'` at `x10` (`x13 = 3`, capacity `x18`), `y` at `x9`; the
push length in `x24`. -/
structure Vals (bL wb : List Hole) (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (ys : List E) (ty : Model.TState)
    (vs' : List E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : LSlots env l R0 m0 live m bL wb w b ct L vs pt (m.getMem (spOf R0 + 0x40#64)) c (regs .x25)
    (regs .x27) (regs .x26) (regs .x21) (regs .x24)
  x : XAt R0 live m pt xs
  children : ChildrenAt R0 live m (2 ^ layerStep L) ch
  y : m.getMem (spOf R0 + 0x1f8#64) = BitVec.ofNat 64 (layerStep L) ∧
    BufLive live (regs .x9) (layerStep L) (layerStep L) ∧ EsAt m (regs .x9) ys
  vals : regs .x13 = 3#64 ∧ BufLive live (regs .x10) 3 (regs .x18).toNat ∧ EsAt m (regs .x10) vs'
  held : regs .x8 = m.getMem (spOf R0 + 0x120#64) ∧ regs .x12 = m.getMem (spOf R0 + 0xe0#64) ∧
    m.getMem (spOf R0 + 0x1e8#64) = 72#64 ∧ m.getMem (spOf R0 + 0x1f0#64) = BitVec.ofNat 64 (16 * layerStep L)
  heap : LHeap env l live0 τ0 live m (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
    eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf (regs .x9) (layerStep L) ++
    eBuf (regs .x10) (regs .x18).toNat) L pt.length (layerSpent L pt.length 12)
  transcript : TranscriptAtH env m (R0 .x12) ty bs
  model : Head l t w b sh ct tc L vs pt ti ∧ (ysRun L vs pt).run ti = some ((c, xs, cl, ch, ys), ty) ∧
    ch.mapM (fun v => Model.multilinearEvalRust v ys) = some vs'

/-! ## The front's `Err` exits

Every `Err` of the front ends at label 186 (the layouts left) or passes 2078 and 2083 (the weights left too); a GKR
layer's `Err` first frees its own blocks from 2355 (the sumcheck's), 2461 (`GkrLayer`), 2482 (a child's
`next_scalars` after the first) or 2603 (the first child's). Labels 2540 and 2551 (`multilinear_eval`'s length
checks) are dead: every child has `2^step` scalars and `y` has `step`. -/

/-- **What every `Err` exit keeps**: the frame (`FrE`), the Model's failure without a panic, the allocator in `x26`, the
layouts (owning `bL`). -/
structure ErrCommon (bc : Model.BytecodeRust) (bL : List Hole) : Prop where
  fr : FrE env live0 R0 m0 regs m
  model : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t
  alloc : regs .x26 = allocW env
  layouts : LayoutsAt l (spOf R0) m bL

/-- **`ErrOut`, label 186**: an `Err` before the weights (the bus grind's), the tag word in `x11`, the payload's
discriminant in `x10` a `VerifierError` variant (`ErrWordOk`'s bound); the layouts left. -/
structure ErrOut (bc : Model.BytecodeRust) (bL : List Hole) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  res : regs .x25 = R0 .x10
  tag : regs .x11 = BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag
  word : (regs .x10).toNat < errVariants
  heap : HeapAt env live0 τ0 live m bL (vbbP l bc)

/-- **`ErrG`, label 2078**: the GKR's `Err`, its payload in `x16`, `x15` (the discriminant `x16` a `VerifierError`
variant); `ALLOC + 8` at `sp + 0x150` (2082 loads it); the layouts and the weights left. -/
structure ErrG (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  res : regs .x25 = R0 .x10
  word : (regs .x16).toNat < errVariants
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  weights : WeightsAt R0 m w wb
  heap : HeapAt env live0 τ0 live m (bL ++ wb) (vbbP l bc)

/-- **`ErrG2`, label 2083**: an `Err` in the slot (every `Err` after the weights passes here), `x10` the allocator's
`ALLOC + 8`, the payload's discriminant written too (`ErrWordOk`); the layouts and the weights left. -/
structure ErrG2 (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  written : m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
    BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag
  word : ErrWordOk m (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)
  a0 : regs .x10 = allocW env + 8#64
  weights : WeightsAt R0 m w wb
  heap : HeapAt env live0 τ0 live m (bL ++ wb) (vbbP l bc)

/-- **A GKR layer's blocks at its `Err` exit `lbl`**, as the frees after it release them: the first child's
(`sp + 0xe0`, capacity `sp + 0xa8`), the equalities (24-byte `Option<E>`s, capacity `sp + 0x80`), the point
(`sp + 0x120`, `sp + 0xc0`), the values (`sp + 0xb0`, capacity `sp + 0xb8`); at 2482 and 2461 also the children
(at `sp + 0x148`, `x18 + 1` or `x22` of them filled) and their buffer; at 2461 the products (`x18`, capacity `x9`). -/
def layerErrRest (lbl : Nat) (regs : Reg → Word) (M : MachineState) (sp : Word) : List Hole :=
  let tail (eqp : Word) := vBuf GenF.Layouts.OptionE.byteSize eqp (M.getMem (sp + 0x80#64)).toNat ++
    eBuf (M.getMem (sp + 0x120#64)) (M.getMem (sp + 0xc0#64)).toNat ++
    eBuf (M.getMem (sp + 0xb0#64)) (M.getMem (sp + 0xb8#64)).toNat
  let at2603 := eBuf (M.getMem (sp + 0xe0#64)) (M.getMem (sp + 0xa8#64)).toNat ++ tail (M.getMem (sp + 0x40#64))
  if lbl = 2355 then tail (regs .x18)
  else if lbl = 2603 then at2603
  else if lbl = 2482 then childBufs M (M.getMem (sp + 0x148#64)) ((regs .x18).toNat + 1) ++
    vBuf GenF.Layouts.Vec.byteSize (M.getMem (sp + 0x148#64)) (regs .x11).toNat ++ at2603
  else eBuf (regs .x18) (regs .x9).toNat ++ childBufs M (M.getMem (sp + 0x148#64)) (regs .x22).toNat ++
    vBuf GenF.Layouts.Vec.byteSize (M.getMem (sp + 0x148#64)) (M.getMem (sp + 0x70#64)).toNat ++ at2603

/-- **`ErrL`, labels 2355, 2461, 2482, 2603** (`lbl`): a GKR layer's `Err`; `ALLOC + 8` at `sp + 0x150` (every
free's `a0`); at 2603 and 2482 the first child's buffer also in `x14` (2609 frees it); at 2482 a later child's
`next_scalars` error word in `x19`, `StreamExhausted` (`NextScalarsC`'s `Err` post, review R3-3: the tests at 829
and 921 of that word against `2^64 - 1` take the `Err` exit; 2603 also joins the `GkrLayer` exit, so its error word
at `sp + 0x148` is either); the discriminant a `VerifierError` variant where it is a word here (`x16` at 2355, the
sumcheck's; `sp + 0x148` at 2603); the layouts, the weights and the layer's blocks (`layerErrRest`) left; at 2482
and 2461 the count of child records the free loops at 2492 and 2573 read (`x18 + 1`, `x22`) at most the children's
capacity (`x11`, `sp + 0x70`). -/
structure ErrL (bc : Model.BytecodeRust) (lbl : Nat) (bL wb : List Hole) (w : List E) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  res : regs .x25 = R0 .x10
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  x14 : lbl = 2603 ∨ lbl = 2482 → regs .x14 = m.getMem (spOf R0 + 0xe0#64)
  stream : lbl = 2482 → regs .x19 = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag
  word : (lbl = 2355 → (regs .x16).toNat < errVariants) ∧
    (lbl = 2603 → (m.getMem (spOf R0 + 0x148#64)).toNat < errVariants)
  weights : WeightsAt R0 m w wb
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ layerErrRest lbl regs m (spOf R0)) (vbbP l bc)
  kids : (lbl = 2482 → (regs .x18).toNat + 1 ≤ (regs .x11).toNat) ∧
    (lbl = 2461 → (regs .x22).toNat ≤ (m.getMem (spOf R0 + 0x70#64)).toNat)

/-- **`MlCall`, labels 1857 and 1903**: the GKR layer's `multilinear_eval(child, y)` calls (the first child, then the
loop over the other two), the child's evaluations `mle` at `(x11, x12)` and `y` at `(x13, x14)`, `2 ^ |y|` of them
(each child is `next_scalars(2^step)`, `y` is `samples(step)`: so `multilinear_eval`'s length checks pass, and its
`Err` exits 2540 and 2551 are dead). The result (`ResultE`) at `sp + 0x3c0`, on this frame, apart from each nonempty
input, in the form of track F's coming `MultilinearEvalEPre` conjuncts, which the cut then discharges; the rest of that
`Pre` comes from `GInv`'s heap and window facts. -/
structure MlCall (mle pt : List E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slot : regs .x10 = spOf R0 + 0x3c0#64
  lens : regs .x12 = BitVec.ofNat 64 mle.length ∧ regs .x14 = BitVec.ofNat 64 pt.length
  mle_len : mle.length = 2 ^ pt.length
  apart_mle : mle = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x11).toNat ∨
    (regs .x11).toNat + 16 * mle.length ≤ (regs .x10).toNat
  apart_pt : pt = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x13).toNat ∨
    (regs .x13).toNat + 16 * pt.length ≤ (regs .x10).toNat

/-! ## The cuts after the GKR

From label 2121 to 2747 every state cut keeps `PostHd` (the transcript's, the slot's and the layout's addresses, the
allocator's static, the two logs, `beta`; `res` and `la` in `x25`, `x27` before label 2338, at `sp + 0x10` and in
`x21` after it) and `Kept` (the weights, the point at `sp + 0x2d8`, the tree values at `sp + 0x140`). Each heap is
`HeapAt` of the blocks the cut names, in the order the parts allocate them, against `spentTo`'s prefix of the parts
done. From `Fin` on, each cut ends with the negations of the panics checked so far (`VerifyBusBalanceFail`'s
disjuncts, some also failing in the Model, such as `EvaluateFail`), the pieces of
`FailSplit.lean`'s split of `VerifyBusBalanceFail` as its definitions unfold: the early checks (`pt_mem`, `pt_bc`,
`mem_len`, `eval`, then one `early`), the sides before (`sides_ok`), the side's blocks before (`blocks_ok`) and the
current block's checks (`blk_*`); `OkOut` ends with `claims_cap` and `no_fail`. -/

/-- **What the post-GKR parts keep in the frame**, `res` and `la` at `hres`, `hla`. -/
structure PostHd (b : E) (hres hla : Word) : Prop where
  ta : m.getMem (spOf R0 + 0x160#64) = R0 .x12
  res : hres = R0 .x10
  la : hla = R0 .x11
  alloc : regs .x26 = allocW env ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  beta : (m.getMem (spOf R0 + 0xf8#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs b

/-- **What the post-GKR parts keep until the result's copy**: the weights (owning `wb`), the point at `sp + 0x2d8`
(capacity its length, owning `bp`), the tree values at `sp + 0x140` (three, capacity `vcap`). -/
structure Kept (wb bp : List Hole) (w pt tv : List E) (vcap : Nat) : Prop where
  weights : WeightsAt R0 m w wb
  point : EVecAtH m (spOf R0 + 0x2d8#64) (pt.map Model.limbs) bp ∧
    m.getMem (spOf R0 + 0x2d8#64) = BitVec.ofNat 64 pt.length
  values : BufLive live (m.getMem (spOf R0 + 0x140#64)) 3 vcap ∧ EsAt m (m.getMem (spOf R0 + 0x140#64)) tv

/-- `memory` at `sp + 0x2f0` (capacity four), owning `bm`. -/
def MemAt (mem : List E) (bm : List Hole) : Prop :=
  EVecAtH m (spOf R0 + 0x2f0#64) (mem.map Model.limbs) bm ∧ m.getMem (spOf R0 + 0x2f0#64) = 4#64

/-- The four claims at `sp + 0x308` (capacity four), owning `bk`, in use. -/
def ClaimsAt (cs : List ColumnClaim) (bk : List Hole) : Prop :=
  ColumnClaimsAtH m (spOf R0 + 0x308#64) cs bk ∧ m.getMem (spOf R0 + 0x308#64) = 4#64 ∧ ∀ h ∈ bk, h ∈ live

/-- `memory_final` (`x23`, `sp + 0x1e8`) and `bytecode_final` (`sp + 0x1f0`) as labels 2293 to 2716 keep them. -/
structure FinAt (mf bf : E) : Prop where
  mf : (regs .x23, m.getMem (spOf R0 + 0x1e8#64)) = Model.limbs mf
  bf : (m.getMem (spOf R0 + 0x1f0#64), m.getMem (spOf R0 + 0x1f8#64)) = Model.limbs bf

/-- `memory_index`, `bytecode_index`, `bytecode_share` at `sp + 0x320`, `0x330`, `0x340`. -/
structure ShareAt (mi bi sh : E) : Prop where
  mi : (m.getMem (spOf R0 + 0x320#64), m.getMem (spOf R0 + 0x328#64)) = Model.limbs mi
  bi : (m.getMem (spOf R0 + 0x330#64), m.getMem (spOf R0 + 0x338#64)) = Model.limbs bi
  share : (m.getMem (spOf R0 + 0x340#64), m.getMem (spOf R0 + 0x348#64)) = Model.limbs sh

/-- The bytecode sumcheck's point at `sp + 0xb8` (four, capacity four at `sp + 0xb0`). -/
def SlotAt (slot : List E) : Prop :=
  m.getMem (spOf R0 + 0xb0#64) = 4#64 ∧ BufLive live (m.getMem (spOf R0 + 0xb8#64)) 4 4 ∧
    EsAt m (m.getMem (spOf R0 + 0xb8#64)) slot

/-- `bytecode_point` at `sp + 0x350` (capacity its length), owning `bb`. -/
def BpAt (bpt : List E) (bb : List Hole) : Prop :=
  EVecAtH m (spOf R0 + 0x350#64) (bpt.map Model.limbs) bb ∧
    m.getMem (spOf R0 + 0x350#64) = BitVec.ofNat 64 bpt.length

/-- **The push, pull and count blocks' pointers and lengths** at `pP`, `pL`, `qP`, `qL`, `cP`, `cL`: the side
records' words (2753 to 2790). -/
def BlocksIn (pP pL qP qL cP cL : Word) : Prop :=
  pP = blocksPtr R0 m0 GenF.Layouts.Layout.push ∧ pL = BitVec.ofNat 64 l.push.length ∧
    qP = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧ qL = BitVec.ofNat 64 l.pull.length ∧
    cP = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧ cL = BitVec.ofNat 64 l.count.length

/-- **`Mem`, label 2121**: the GKR done and, checked, `count ≠ 0`, at `tm`: the point at `sp + 0x2d8` (length also in
`x12`, its pointer also at `sp + 0x120`), the tree values at `x23` (three, `x11`; capacity `x18`); the transcript in
`x9`, the push, pull and count blocks (`BlocksIn`), the count's length at `sp + 0xd0`. -/
structure Mem (bc : Model.BytecodeRust) (bL wb bp : List Hole) (w : List E) (b ct : E) (pt tv : List E)
    (tm : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  hd : PostHd env l R0 regs m b (regs .x25) (regs .x27)
  weights : WeightsAt R0 m w wb
  point : EVecAtH m (spOf R0 + 0x2d8#64) (pt.map Model.limbs) bp ∧
    m.getMem (spOf R0 + 0x2d8#64) = BitVec.ofNat 64 pt.length
  point_len : regs .x12 = BitVec.ofNat 64 pt.length
  values : regs .x11 = 3#64 ∧ BufLive live (regs .x23) 3 (regs .x18).toNat ∧ EsAt m (regs .x23) tv
  count : (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  tr : regs .x9 = R0 .x12
  blocks : BlocksIn l R0 m0 (regs .x21) (regs .x19) (regs .x20) (m.getMem (spOf R0 + 0x108#64)) (regs .x24)
    (regs .x22)
  count_len : m.getMem (spOf R0 + 0xd0#64) = BitVec.ofNat 64 l.count.length
  point_ptr : m.getMem (spOf R0 + 0x120#64) = m.getMem (spOf R0 + 0x2e0#64)
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ bp ++ eBuf (regs .x23) (regs .x18).toNat) (spentTo l bc 4)
  transcript : TranscriptAtH env m (R0 .x12) tm bs
  model : (memRun l).run t = some ((w, b, ct, pt, tv), tm)

/-- **`Fin`, label 2208**: after `memory` (owning `bm`), `memory_final` (`x23`, `x8`), `bytecode_final` (`x12`,
`x11`), at `tf`; the tree values' capacity in `x18` (their length at `sp + 0xf0`), the blocks, the point's pointer.
-/
structure Fin (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid) (tf : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  hd : PostHd env l R0 regs m M.b (regs .x25) (regs .x27)
  kept : Kept R0 live m wb bp M.w M.pt M.tv (regs .x18).toNat
  memory : MemAt R0 m M.mem bm
  mf : (regs .x23, regs .x8) = Model.limbs M.mf
  bf : (regs .x12, regs .x11) = Model.limbs M.bf
  blocks : BlocksIn l R0 m0 (regs .x21) (regs .x19) (regs .x20) (m.getMem (spOf R0 + 0x108#64)) (regs .x24)
    (regs .x22)
  values_len : m.getMem (spOf R0 + 0xf0#64) = 3#64
  point_ptr : m.getMem (spOf R0 + 0x120#64) = m.getMem (spOf R0 + 0x2e0#64)
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ bp ++ eBuf (m.getMem (spOf R0 + 0x140#64)) (regs .x18).toNat ++ bm)
    (spentTo l bc 5)
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  model : (finRun l).run t = some (M, tf)
  pt_mem : ¬ M.pt.length < l.logMemory
  pt_bc : ¬ M.pt.length < l.logBytecode

/-- The tree values' capacity from label 2293 on. -/
abbrev vcapOf (R0 : Reg → Word) (m : MachineState) : Nat := (m.getMem (spOf R0 + 0xc0#64)).toNat

/-- The blocks of `Kept`, `memory` and the claims. -/
def clOwn (bL wb bp bm bk : List Hole) (R0 : Reg → Word) (m : MachineState) : List Hole :=
  bL ++ wb ++ bp ++ eBuf (m.getMem (spOf R0 + 0x140#64)) (vcapOf R0 m) ++ bm ++ bk

/-- **`Cl`, label 2293**: the four claims at `sp + 0x308` (owning `bk`), at `tf`; the point's pointer in `x8`,
`log_bytecode` in `x24`, the blocks, the tree values' length. -/
structure Cl (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (tf : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  hd : PostHd env l R0 regs m M.b (regs .x25) (regs .x27)
  kept : Kept R0 live m wb bp M.w M.pt M.tv (vcapOf R0 m)
  memory : MemAt R0 m M.mem bm
  claims : ClaimsAt R0 live m (M.claims l) bk
  fin : FinAt R0 regs m M.mf M.bf
  point_ptr : regs .x8 = m.getMem (spOf R0 + 0x2e0#64)
  lb : regs .x24 = BitVec.ofNat 64 l.logBytecode
  blocks : BlocksIn l R0 m0 (regs .x21) (m.getMem (spOf R0 + 0x38#64)) (m.getMem (spOf R0 + 0x98#64))
    (m.getMem (spOf R0 + 0x108#64)) (m.getMem (spOf R0 + 0x90#64)) (regs .x22)
  values_len : m.getMem (spOf R0 + 0xf0#64) = 3#64
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m) (spentTo l bc 10)
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  model : (finRun l).run t = some (M, tf)
  pt_mem : ¬ M.pt.length < l.logMemory
  pt_bc : ¬ M.pt.length < l.logBytecode
  mem_len : ¬ M.mem.length < 2

/-- **`Bs`, label 2403**: after the bytecode sumcheck (its point at `sp + 0xb8`, its claim in `x19`, `x18`) and
`bytecode_value` (`x27`, `x25`), at `tb`; `res` at `sp + 0x10`, `la` in `x21`; the point's pointer, `4` in `x9`, the
transcript in `x20`, the blocks, the tree values' length. -/
structure Bs (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (V : Bcv) (tb : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  hd : PostHd env l R0 regs m V.mid.b (m.getMem (spOf R0 + 0x10#64)) (regs .x21)
  kept : Kept R0 live m wb bp V.mid.w V.mid.pt V.mid.tv (vcapOf R0 m)
  memory : MemAt R0 m V.mid.mem bm
  claims : ClaimsAt R0 live m (V.mid.claims l) bk
  fin : FinAt R0 regs m V.mid.mf V.mid.bf
  share : ShareAt R0 m (V.mid.mi l) (V.mid.bi l) V.sh
  slot_point : SlotAt R0 live m V.slot
  sc_claim : (regs .x19, regs .x18) = Model.limbs V.claim
  bv : (regs .x27, regs .x25) = Model.limbs V.bv
  point_ptr : regs .x8 = m.getMem (spOf R0 + 0x2e0#64)
  slot_len : regs .x9 = 4#64
  tr : regs .x20 = R0 .x12
  blocks : BlocksIn l R0 m0 (m.getMem (spOf R0 + 0x18#64)) (m.getMem (spOf R0 + 0x38#64)) (m.getMem (spOf R0 + 0x98#64))
    (m.getMem (spOf R0 + 0x108#64)) (m.getMem (spOf R0 + 0x90#64)) (regs .x22)
  values_len : m.getMem (spOf R0 + 0xf0#64) = 3#64
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m ++
    eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat) (spentTo l bc 11)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : (bvRun l).run t = some (V, tb)
  pt_mem : ¬ V.mid.pt.length < l.logMemory
  pt_bc : ¬ V.mid.pt.length < l.logBytecode
  mem_len : ¬ V.mid.mem.length < 2

/-- The blocks of `Bs` and `bytecode_point`'s (`bb`). -/
def bpOwn (bL wb bp bm bk bb : List Hole) (R0 : Reg → Word) (m : MachineState) : List Hole :=
  clOwn bL wb bp bm bk R0 m ++ eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat ++ bb

/-- **`Bp`, label 2415**: `bytecode_point` at `sp + 0x350` (owning `bb`), at `tb`; `4` in `x9`, the transcript in
`x20`, `x24 = x23`, the blocks, the tree values' length. -/
structure Bp (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  hd : PostHd env l R0 regs m V.mid.b (m.getMem (spOf R0 + 0x10#64)) (regs .x21)
  kept : Kept R0 live m wb bp V.mid.w V.mid.pt V.mid.tv (vcapOf R0 m)
  memory : MemAt R0 m V.mid.mem bm
  claims : ClaimsAt R0 live m (V.mid.claims l) bk
  fin : FinAt R0 regs m V.mid.mf V.mid.bf
  share : ShareAt R0 m (V.mid.mi l) (V.mid.bi l) V.sh
  slot_point : SlotAt R0 live m V.slot
  bpoint : BpAt R0 m (V.bpoint l) bb
  sc_claim : (regs .x19, regs .x18) = Model.limbs V.claim
  bv : (regs .x27, regs .x25) = Model.limbs V.bv
  slot_len : regs .x9 = 4#64
  tr : regs .x20 = R0 .x12
  mf_lo : regs .x24 = regs .x23
  blocks : BlocksIn l R0 m0 (m.getMem (spOf R0 + 0x18#64)) (m.getMem (spOf R0 + 0x38#64)) (m.getMem (spOf R0 + 0x98#64))
    (m.getMem (spOf R0 + 0x108#64)) (m.getMem (spOf R0 + 0x90#64)) (regs .x22)
  values_len : m.getMem (spOf R0 + 0xf0#64) = 3#64
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (bpOwn bL wb bp bm bk bb R0 m) (spentTo l bc 12)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : (bvRun l).run t = some (V, tb)
  pt_mem : ¬ V.mid.pt.length < l.logMemory
  pt_bc : ¬ V.mid.pt.length < l.logBytecode
  mem_len : ¬ V.mid.mem.length < 2

/-- **`Chkd`, label 2668**: the bytecode checks passed, or skipped unchecked, at `tb`; `x24 = x23`, the blocks,
the tree values' length. -/
structure Chkd (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  hd : PostHd env l R0 regs m V.mid.b (m.getMem (spOf R0 + 0x10#64)) (regs .x21)
  kept : Kept R0 live m wb bp V.mid.w V.mid.pt V.mid.tv (vcapOf R0 m)
  memory : MemAt R0 m V.mid.mem bm
  claims : ClaimsAt R0 live m (V.mid.claims l) bk
  fin : FinAt R0 regs m V.mid.mf V.mid.bf
  share : ShareAt R0 m (V.mid.mi l) (V.mid.bi l) V.sh
  slot_point : SlotAt R0 live m V.slot
  bpoint : BpAt R0 m (V.bpoint l) bb
  mf_lo : regs .x24 = regs .x23
  blocks : BlocksIn l R0 m0 (m.getMem (spOf R0 + 0x18#64)) (m.getMem (spOf R0 + 0x38#64)) (m.getMem (spOf R0 + 0x98#64))
    (m.getMem (spOf R0 + 0x108#64)) (m.getMem (spOf R0 + 0x90#64)) (regs .x22)
  values_len : m.getMem (spOf R0 + 0xf0#64) = 3#64
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (bpOwn bL wb bp bm bk bb R0 m) (spentTo l bc 14)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : (chkdRun l bc).run t = some (V, tb)
  pt_mem : ¬ V.mid.pt.length < l.logMemory
  pt_bc : ¬ V.mid.pt.length < l.logBytecode
  mem_len : ¬ V.mid.mem.length < 2
  eval : ¬ (tb.checked = true ∧ EvaluateFail bc (V.bpoint l))

/-! ### The sides -/

/-- **What the side loop keeps**: the slot's address at `sp + 0x10`, the allocator's static in `x26`, `x27` (and at
`sp + 0x68`, `sp + 0x150`, which 3149 and 3150 reload), the tables' pointer and length at `sp + 0x128`, `sp + 0x130`.
-/
structure SideHd (l : Model.LayoutRust) : Prop where
  res : m.getMem (spOf R0 + 0x10#64) = R0 .x10
  alloc : regs .x26 = allocW env ∧ regs .x27 = allocW env + 8#64
  tables : m.getMem (spOf R0 + 0x128#64) = blocksPtr R0 m0 GenF.Layouts.Layout.tables ∧
    m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.tables.length
  alloc_slots : m.getMem (spOf R0 + 0x68#64) = allocW env ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64

/-- Side `k`'s record at `sp + 0x3d0 + 80 k`: its fingerprints' `Vec` (capacity its length, owning `bf`), its blocks'
pointer and length, its layout's address, its weights, its `beta`; where the weights lie (`wloc`): sides `0` and `1`
the weights' buffer `Rest` owns (`sp + 0x2c8`, copied into the records at 2758 and 2770), side `2` static data
(`[1]`, in a window and 8-aligned, so that 2997 and 2998 may load it), so that callee frames and stores keep them. -/
def RecordAt (w : List E) (b : E) (fp0 fp1 : List E) (k : Nat) (bf : List Hole) : Prop :=
  let r := spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)
  let (blocks, _, fp, sw, sb) := sideArgs l w b fp0 fp1 k
  EVecAtH m r (fp.map Model.limbs) bf ∧ m.getMem r = BitVec.ofNat 64 fp.length ∧
    m.getMem (r + 24#64) = blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) ∧
    m.getMem (r + 32#64) = BitVec.ofNat 64 blocks.length ∧
    m.getMem (r + 40#64) = spOf R0 + BitVec.ofNat 64 (0x218 + 56 * k) ∧
    m.getMem (r + 56#64) = BitVec.ofNat 64 sw.length ∧ EsAt m (m.getMem (r + 48#64)) sw ∧
    (m.getMem (r + 64#64), m.getMem (r + 72#64)) = Model.limbs sb ∧
    (k < 2 → m.getMem (r + 48#64) = m.getMem (spOf R0 + 0x2c8#64)) ∧
    (k = 2 → inWindow (m.getMem (r + 48#64)) 16 = true ∧ (m.getMem (r + 48#64)).toNat % 8 = 0 ∧
      ∀ M, env.Static M → EsAt M (m.getMem (r + 48#64)) sw)

/-- **The sides' records from `k0` on** (the iterator's end, three, at `sp + 0x3c8`), the record of side `k` owning
`bfs[k - k0]`. -/
def RecordsAt (w : List E) (b : E) (fp0 fp1 : List E) (k0 : Nat) (bfs : List (List Hole)) : Prop :=
  m.getMem (spOf R0 + 0x3c8#64) = 3#64 ∧ bfs.length = 3 - k0 ∧
    ∀ i (hi : i < bfs.length), RecordAt env l R0 m0 m w b fp0 fp1 (k0 + i) bfs[i]

/-- The terms' capacities of the `Vec<Vec<Form>>` at `a`: row `i`'s form `j` has capacity `caps[i][j]`. -/
def FormCapsAt (M : MachineState) (a : Word) (caps : List (List Nat)) : Prop :=
  ∀ i (hi : i < caps.length) j (hj : j < caps[i].length),
    let row := M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * i)
    M.getMem (M.getMem (row + 8#64) + BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 caps[i][j]

/-- **The forms** at `sp + 0x3a8` (capacity `|tables|`, owning `bfm`, in use) and their terms' capacities. -/
structure FormsAt (fs : List (List Form)) (caps : List (List Nat)) (bfm : List Hole) : Prop where
  forms : FormVecsAtH m (spOf R0 + 0x3a8#64) fs bfm ∧ (∀ h ∈ bfm, h ∈ live) ∧
    m.getMem (spOf R0 + 0x3a8#64) = BitVec.ofNat 64 l.tables.length
  caps : FormCapsAt m (spOf R0 + 0x3a8#64) caps

/-- The totals so far at `sp + 0x390` (capacity `0` before the first side's, then four), owning `bt`. -/
def TotalsAt (ts : List E) (bt : List Hole) : Prop :=
  EVecAtH m (spOf R0 + 0x390#64) (ts.map Model.limbs) bt ∧
    m.getMem (spOf R0 + 0x390#64) = if ts = [] then 0#64 else 4#64

/-- **What the side loop keeps of the parts before it**: `Kept`, `memory`, the claims, the sumcheck point,
`bytecode_point`, `|tree_values|` at `sp + 0xf0` (3340 bounds `tree_values[side]` by it). -/
structure Rest (wb bp bm bk bb : List Hole) (V : Bcv) : Prop where
  kept : Kept R0 live m wb bp V.mid.w V.mid.pt V.mid.tv (vcapOf R0 m)
  memory : MemAt R0 m V.mid.mem bm
  claims : ClaimsAt R0 live m (V.mid.claims l) bk
  slot_point : SlotAt R0 live m V.slot
  bpoint : BpAt R0 m (V.bpoint l) bb
  values_len : m.getMem (spOf R0 + 0xf0#64) = 3#64

/-- The side loop's own blocks: `Bp`'s, the records' fingerprints from side `k0` on, the forms', the totals'. -/
def sideOwn (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole) (R0 : Reg → Word)
    (m : MachineState) : List Hole :=
  bpOwn bL wb bp bm bk bb R0 m ++ bfs.flatten ++ bfm ++ bt

/-- **The Model up to side `k`**: the checks passed, both fingerprints, and the sides before `k` done with the
forms `fs` and the totals `ts`. -/
def SidesModel (bc : Model.BytecodeRust) (t : Model.TState) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E)
    (k : Nat) (fs : List (List Form)) (ts : List E) : Prop :=
  (chkdRun l bc).run t = some (V, tb) ∧ V.fp0 l = some fp0 ∧ V.fp1 l = some fp1 ∧
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 k = some (fs, ts)

/-- **`SInv`, label 2797**: the side loop's head at side `k < 3` (`x24`), the forms `fs` and totals `ts` of the sides
before. -/
structure SInv (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  side : regs .x24 = BitVec.ofNat 64 k
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 k bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fs (fcAt l k).2 bfm
  totals : TotalsAt R0 m ts bt
  heap : HeapAt env live0 τ0 live m (sideOwn bL wb bp bm bk bb bfs bfm bt R0 m) (spentTo l bc (17 + k))
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : SidesModel l bc t V tb fp0 fp1 k fs ts ∧ k < 3
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2

/-- **What the block loop keeps of side `k`** (`S`'s selectors and known part, the side's `beta` and weights `sw`,
`n` blocks): the selectors at `sp + 0xf8` and `sp + 0x178` (lengths at `sp + 0xe8`, `sp + 0xc8`, no more than the
capacities at `sp + 0x4d8`, `sp + 0x4f0` that 3321 and 3324 hand `E::sum`), `known`, `beta`
at `sp + 0x4c8`, the weights from `sp + 0x118` (length `sp + 0x120`, one past it at `sp + 0x110`), the loop's words,
record `k`'s buffer's pointer and capacity at `sp + 0xd8`, `sp + 0xe0` (3375 to 3382 free it); where the weights lie
(`sw_loc`, as `RecordAt`'s `wloc`). -/
structure LoopAt (l : Model.LayoutRust) (k n : Nat) (S : SideVals) (sw : List E) (sb : E) : Prop where
  fsel : m.getMem (spOf R0 + 0xe8#64) = BitVec.ofNat 64 S.fsel.length ∧
    (S.fsel = [] ∨ EsAt m (m.getMem (spOf R0 + 0xf8#64)) S.fsel)
  tsel : m.getMem (spOf R0 + 0xc8#64) = BitVec.ofNat 64 S.tsel.length ∧
    (S.tsel = [] ∨ EsAt m (m.getMem (spOf R0 + 0x178#64)) S.tsel)
  fsel_cap : S.fsel.length ≤ (m.getMem (spOf R0 + 0x4d8#64)).toNat
  tsel_cap : S.tsel.length ≤ (m.getMem (spOf R0 + 0x4f0#64)).toNat
  known : (m.getMem (spOf R0 + 0x108#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs S.known
  sbeta : (m.getMem (spOf R0 + 0x4c8#64), m.getMem (spOf R0 + 0x4d0#64)) = Model.limbs sb
  sw_loc : (k < 2 → m.getMem (spOf R0 + 0x118#64) - 8#64 = m.getMem (spOf R0 + 0x2c8#64)) ∧
    (k = 2 → inWindow (m.getMem (spOf R0 + 0x118#64) - 8#64) 16 = true ∧
      (m.getMem (spOf R0 + 0x118#64) - 8#64).toNat % 8 = 0 ∧
      ∀ M, env.Static M → EsAt M (m.getMem (spOf R0 + 0x118#64) - 8#64) sw)
  sw : m.getMem (spOf R0 + 0x120#64) = BitVec.ofNat 64 sw.length ∧ EsAt m (m.getMem (spOf R0 + 0x118#64) - 8#64) sw
  words : m.getMem (spOf R0 + 0x148#64) = BitVec.ofNat 64 k ∧ m.getMem (spOf R0 + 0x138#64) = BitVec.ofNat 64 n ∧
    m.getMem (spOf R0 + 0x158#64) = m.getMem (spOf R0 + 0x3b0#64) ∧
    m.getMem (spOf R0 + 0x160#64) = BitVec.ofNat 64 l.tables.length ∧
    m.getMem (spOf R0 + 0x168#64) = blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) ∧
    m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k)
  fp : m.getMem (spOf R0 + 0xd8#64) = m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k))
  sw_end : m.getMem (spOf R0 + 0x110#64) = m.getMem (spOf R0 + 0x120#64) + 1#64

/-- The block loop's own blocks: the side loop's, side `k`'s fingerprints (record `k`'s buffer, now shifted in
place), the two selector buffers (capacities `sp + 0x4d8`, `sp + 0x4f0`), the shifted fingerprints (`sp + 0xd0`,
capacity `sp + 0x508`). -/
def loopOwn (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole) (k : Nat)
    (R0 : Reg → Word) (m : MachineState) : List Hole :=
  let r := spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)
  sideOwn bL wb bp bm bk bb bfs bfm bt R0 m ++ eBuf (m.getMem (r + 8#64)) (m.getMem r).toNat ++
    eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat ++
    eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat ++
    eBuf (m.getMem (spOf R0 + 0xd0#64)) (m.getMem (spOf R0 + 0x508#64)).toNat

/-- **Side `k` in the Model**: `SidesModel` at `k`, its selectors and known part `S`, and its block loop after `j`
blocks, the forms `fj` and the partial total `pr`. -/
def BlocksModel (bc : Model.BytecodeRust) (t : Model.TState) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E)
    (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals) (j : Nat) (fj : List (List Form)) (pr : E) : Prop :=
  let (bl, L, fp, sw, sb) := sideArgs l V.mid.w V.mid.b fp0 fp1 k
  SidesModel l bc t V tb fp0 fp1 k fs ts ∧ k < 3 ∧ sideVals V.mid.pt L fp sb = some S ∧
    blocksTo l V.mid.pt k sw sb S bl fs j = (fj, pr)

/-- The terms' capacities after side `k`'s first `j` blocks. -/
def capsTo (l : Model.LayoutRust) (k j : Nat) : List (List Nat) :=
  ((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k) |>.2

/-- **`BInv`, label 2930**: the block loop's head at block `j` (`x23`) of side `k` (`x24`), `n` blocks (`x22`), the
partial total `pr` in `x13`, `x25`; the forms `fj`. The top within the rest of the side's blocks and the totals'
growth (3391, after `BOut`) of `spentTo`'s prefix through side `k`. -/
structure BInv (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals)
    (j : Nat) (fj : List (List Form)) (pr : E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  side : regs .x24 = BitVec.ofNat 64 k
  blk : regs .x23 = BitVec.ofNat 64 j
  n : regs .x22 = BitVec.ofNat 64 (min S.tsel.length (sideBlocks l k).length) ∧
    j < min S.tsel.length (sideBlocks l k).length
  part : (regs .x13, regs .x25) = Model.limbs pr
  loop : LoopAt env R0 m0 m l k (min S.tsel.length (sideBlocks l k).length) S
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fj (capsTo l k j) bfm
  totals : TotalsAt R0 m ts bt
  perm : live.Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ++ live0)
  allocator : ∃ τ, HeapPre env.alloc live [] τ m
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧
    τ + blocksP k ((sideBlocks l k).take j |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop j) +
      alignSize (4 * GenF.Layouts.E.byteSize) ≤ τ0 + spentTo l bc (18 + k)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)

/-- **`BOut`, label 3313**: side `k`'s block loop done, `n` blocks (`x23`), its partial total `pr` in `x13`, `x25`;
the forms `fn`; the side's budget less the totals' growth, which 3391 spends after this cut (on side 0). -/
structure BOut (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals)
    (fn : List (List Form)) (pr : E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  side : regs .x24 = BitVec.ofNat 64 k
  n : regs .x23 = BitVec.ofNat 64 (min S.tsel.length (sideBlocks l k).length)
  part : (regs .x13, regs .x25) = Model.limbs pr
  loop : LoopAt env R0 m0 m l k (min S.tsel.length (sideBlocks l k).length) S
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fn (fcAt l (k + 1)).2 bfm
  totals : TotalsAt R0 m ts bt
  heap : HeapAt env live0 τ0 live m (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m)
    (spentTo l bc (18 + k) - alignSize (4 * GenF.Layouts.E.byteSize))
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S (min S.tsel.length (sideBlocks l k).length) fn pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take (min S.tsel.length (sideBlocks l k).length),
    ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)

/-- **`SOut`, label 3395**: the three sides done (`x24 = 3`), the forms `fs` and the totals `ts` (four); the records'
iterator's end, `3` at `sp + 0x3c8`, which the drop at 3400 reads. -/
structure SOut (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfm bt : List Hole) (V : Bcv)
    (tb : Model.TState) (fp0 fp1 : List E) (fs : List (List Form)) (ts : List E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  side : regs .x24 = 3#64
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fs (fcAt l 3).2 bfm
  totals : TotalsAt R0 m ts bt ∧ m.getMem (spOf R0 + 0x390#64) = 4#64
  layouts : LayoutsAt l (spOf R0) m bL
  iter_end : m.getMem (spOf R0 + 0x3c8#64) = 3#64
  heap : HeapAt env live0 τ0 live m (sideOwn bL wb bp bm bk bb [] bfm bt R0 m) (spentTo l bc 20)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : SidesModel l bc t V tb fp0 fp1 3 fs ts
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range 3, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2

/-- **`OkOut`, label 3448**: the `BusResult` `r` copied to the slot (owning `brs`, in use, distinct), the sumcheck
point freed; `memory` (owning `bm`), the tree values and the weights still in use, at `tr`. -/
structure OkOut (bc : Model.BytecodeRust) (bL wb bm brs : List Hole) (V : Bcv) (tb : Model.TState)
    (r : Model.BusResultRust) (tr : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  res : m.getMem (spOf R0 + 0x10#64) = R0 .x10
  alloc : regs .x26 = allocW env ∧ regs .x27 = allocW env + 8#64 ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  result : BusResultAtH m (R0 .x10) r brs ∧ (∀ h ∈ brs, h ∈ live) ∧ brs.Nodup
  rest : EVecAtH m (spOf R0 + 0x2f0#64) (V.mid.mem.map Model.limbs) bm ∧
    BufLive live (m.getMem (spOf R0 + 0x140#64)) 3 (vcapOf R0 m) ∧ WeightsAt R0 m V.mid.w wb
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ eBuf (m.getMem (spOf R0 + 0x140#64)) (vcapOf R0 m) ++ bm ++ brs)
    (spentTo l bc 20)
  transcript : TranscriptAtH env m (R0 .x12) tr bs
  model : (chkdRun l bc).run t = some (V, tb) ∧ (Model.verifyBusBalanceRust l bc).run t = some (r, tr)
  claims_cap :
    m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64
  no_fail : ¬ VerifyBusBalanceFail l bc t

/-! ### The call sites after the GKR

Each call cut states the callee's `Pre` at the call (its arguments the Model's), so the cut discharges it. -/

/-- **`TryMapCall`, label 2228**: `[0, 1].try_map(closure 1)` into `sp + 0x3c0`, the captures at `sp + 0x520`: the
memory point (`sp + 0x2e0`, `log_memory`) and `&memory` (`sp + 0x2f0`, owning `bm`). -/
structure TryMapCall (bm : List Hole) (M : Mid) (tf : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slot : regs .x10 = spOf R0 + 0x3c0#64
  cols : regs .x11 = 0#64 ∧ regs .x12 = 1#64
  caps : regs .x13 = spOf R0 + 0x520#64
  cap_low : m.getMem (regs .x13 + 8#64) = m.getMem (spOf R0 + 0x2e0#64) ∧
    m.getMem (regs .x13 + 16#64) = BitVec.ofNat 64 l.logMemory
  cap_mem : m.getMem (regs .x13 + 24#64) = spOf R0 + 0x2f0#64
  pre : ∃ τ, TryMapPre (M.pt.take l.logMemory) M.mem bm live [] τ regs m
  model : (finRun l).run t = some (M, tf)

/-- **`ClaimCall`, labels 2241 and 2273**: closure 0 for column `col` (2: `memory_final` over the memory point, 3:
`bytecode_final` over the bytecode point) into `sp + 0x3c0`. -/
structure ClaimCall (col : Nat) (M : Mid) (tf : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slot : regs .x10 = spOf R0 + 0x3c0#64
  column : regs .x11 = BitVec.ofNat 64 col ∧ (col = 2 ∨ col = 3)
  low : regs .x12 = m.getMem (spOf R0 + 0x2e0#64) ∧
    regs .x13 = BitVec.ofNat 64 (if col = 2 then l.logMemory else l.logBytecode)
  value : (regs .x14, regs .x15) = Model.limbs (if col = 2 then M.mf else M.bf)
  pre : ∃ τ, ClaimPre (M.pt.take (if col = 2 then l.logMemory else l.logBytecode)) (if col = 2 then M.mf else M.bf)
    live [] τ regs m
  model : (finRun l).run t = some (M, tf)

/-- **`ScCall`, label 2328**: `sumcheck(bytecode_share, 3, [None; 4])` into `sp + 0x3c0`, the transcript at `ts`. -/
structure ScCall (M : Mid) (sh : E) (ts : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  share : ShareAt R0 m (M.mi l) (M.bi l) sh
  slot : regs .x10 = spOf R0 + 0x3c0#64
  ta : regs .x11 = R0 .x12
  claim : (regs .x12, regs .x13) = Model.limbs sh
  count : regs .x14 = 3#64
  eqs_len : regs .x16 = 4#64
  pre : TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize ts m ∧
    (regs .x15).toNat % 8 = 0 ∧ ¬ (env.alloc.bottom ≤ (regs .x15).toNat ∧ (regs .x15).toNat < env.alloc.top) ∧
    ∀ k < 4, OptEAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k)) none
  transcript : TranscriptAtH env m (R0 .x12) ts bs
  model : (shareRun l).run t = some ((M, sh), ts)

/-- **`EvalCall`, label 2452**: `Bytecode::evaluate(bytecode, &bytecode_point)` into `sp + 0x3c0`. -/
structure EvalCall (bc : Model.BytecodeRust) (V : Bcv) (tb : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slot : regs .x10 = spOf R0 + 0x3c0#64
  bc_addr : regs .x11 = bcAddr m0 (R0 .x11)
  pt : regs .x12 = m.getMem (spOf R0 + 0x358#64) ∧ regs .x13 = BitVec.ofNat 64 (V.bpoint l).length
  pre : ∃ bbs τ, EvaluatePre env bc bbs (V.bpoint l) live τ regs m
  model : (bvRun l).run t = some (V, tb)

/-- Side `k`'s `pc` argument to `frameworkRust`. -/
def fwPc (l : Model.LayoutRust) (k : Nat) : E :=
  if k = 0 then Model.gpowRust 0 else Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)

/-- Side `k`'s `memory_final` argument (`1` on the push side). -/
def fwMc (V : Bcv) (k : Nat) : E := if k = 0 then 1 else V.mid.mf

/-- Side `k`'s `bytecode_final` argument (`1` on the push side). -/
def fwBc (V : Bcv) (k : Nat) : E := if k = 0 then 1 else V.mid.bf

/-- **`FwCall`, labels 2698 and 2716**: closure 2 (`frameworkRust`) for side `k` (0: `pc = gpow 0`, counts `1`;
1: `pc = gpow (2^lb - 1)`, `memory_final`, `bytecode_final`) into `sp + 0x3c0` or `sp + 0x520`; the captures at
`sp + 0x368` (the weights owning `wb`, `memory_index`, `memory` owning `bm`, `bytecode_index`, `bytecode_share`). -/
structure FwCall (bc : Model.BytecodeRust) (k : Nat) (wb bm : List Hole) (V : Bcv) (tb : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slot : regs .x10 = spOf R0 + (if k = 0 then 0x3c0#64 else 0x520#64) ∧ (k = 0 ∨ k = 1)
  caps : regs .x11 = spOf R0 + 0x368#64
  cap_words : m.getMem (spOf R0 + 0x368#64) = spOf R0 + 0x2c0#64 ∧
    m.getMem (spOf R0 + 0x370#64) = spOf R0 + 0x320#64 ∧ m.getMem (spOf R0 + 0x378#64) = spOf R0 + 0x2f0#64 ∧
    m.getMem (spOf R0 + 0x380#64) = spOf R0 + 0x330#64 ∧ m.getMem (spOf R0 + 0x388#64) = spOf R0 + 0x340#64
  args : (regs .x12, regs .x13) = Model.limbs (fwPc l k) ∧ (regs .x14, regs .x15) = Model.limbs (fwMc V k) ∧
    (regs .x16, regs .x17) = Model.limbs (fwBc V k)
  pre : ∃ τ, FrameworkPre V.mid.w V.mid.mem wb bm (V.mid.mi l) (V.mid.bi l) V.sh (fwPc l k) (fwMc V k) (fwBc V k)
    live [] τ regs m
  model : (chkdRun l bc).run t = some (V, tb)

/-- **`FormsCall`, label 2747**: `vec![row; tables.len()]` into `sp + 0x3a8`, the row (three empty forms, owning
`be`, consumed) at `sp + 0x508`. -/
structure FormsCall (bc : Model.BytecodeRust) (V : Bcv) (tb : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : regs .x10 = spOf R0 + 0x3a8#64 ∧ regs .x11 = spOf R0 + 0x508#64
  n : regs .x12 = BitVec.ofNat 64 l.tables.length
  pre : ∃ be τ, FromElemFormsPre (List.replicate 3 {}) be live be τ regs m
  model : (chkdRun l bc).run t = some (V, tb)

/-- **`SelCall`, labels 2829 and 2840**: closure 3 over side `k`'s framework (`tbl = false`) or table placements into
`sp + 0x4d8` or `sp + 0x4f0`; the iterator at `sp + 0x520`, `&point` at `sp + 0x530`. -/
structure SelCall (bc : Model.BytecodeRust) (tbl : Bool) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat)
    (fs : List (List Form)) (ts : List E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slot : regs .x10 = spOf R0 + (if tbl then 0x4f0#64 else 0x4d8#64)
  iter : regs .x11 = spOf R0 + 0x520#64
  point_ref : m.getMem (spOf R0 + 0x530#64) = spOf R0 + 0x2d8#64
  pre : ∃ τ, SelectorsPre env (let L := (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.1
    if tbl then L.tables else L.framework) V.mid.pt live [] τ regs m
  model : SidesModel l bc t V tb fp0 fp1 k fs ts ∧ k < 3

/-- **`ShCall`, label 2851**: closure 5, `beta + f` over side `k`'s fingerprints, into `sp + 0x508`; the iterator at
`sp + 0x520`, `&beta` at `sp + 0x530`. -/
structure ShCall (bc : Model.BytecodeRust) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat)
    (fs : List (List Form)) (ts : List E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slot : regs .x10 = spOf R0 + 0x508#64
  iter : regs .x11 = spOf R0 + 0x520#64
  beta_ref : m.getMem (spOf R0 + 0x530#64) = spOf R0 + 0x4c8#64
  pre : ∃ τ, ShiftedPre (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2
    live [] τ regs m
  model : SidesModel l bc t V tb fp0 fp1 k fs ts ∧ k < 3

/-- The block's form after its first `n` coordinates (`blockFormRust`'s fold, truncated). -/
def partialForm (b : BusBlock) (sw : List E) (sb : E) (n : Nat) : Form :=
  (b.coordinates.zipIdx.take n).foldl
    (fun form (coordinate, slot) => Model.addScaledRust form coordinate (sw.getD slot 0)) (Model.constantRust sb)

/-- The block's form's terms' capacity after its first `n` coordinates (`blockBuildP`'s chain). -/
def partialCap (b : BusBlock) (n : Nat) : Nat :=
  ((b.coordinates.take n).foldl (fun acc c => (Model.addScaledRust acc.1 c 0, capTo acc.2
    (Model.addScaledRust acc.1 c 0).terms.length)) (Model.constantRust 0, 1)).2

/-- **`AsCoord`, label 3003**: `add_scaled(coordinate, side_weights[slot])` into the block's form at `sp + 0x520`
(after `sl` coordinates, its capacity `partialCap`), side `k`'s block `b`. -/
structure AsCoord (b : BusBlock) (sw : List E) (sb : E) (sl : Nat) : Prop where
  fr : Fr env live0 R0 m0 regs m
  self : regs .x10 = spOf R0 + 0x520#64 ∧ m.getMem (regs .x10) = BitVec.ofNat 64 (partialCap b sl)
  other : sl < b.coordinates.length
  weight : (regs .x12, regs .x13) = Model.limbs (sw.getD sl 0)
  pre : ∃ own τ, AddScaledPre (partialForm b sw sb sl) b.coordinates[sl]! live own τ regs m

/-- What block `j`'s `add_scaled` into `forms[owner][side]` and the side's later blocks allocate, from the forms
`fc` before it (`blocksP`'s summand for `b` less `blockBuildP`'s part, then the rest). -/
def asFormP (k : Nat) (fc : List (List Form) × List (List Nat)) (b : BusBlock) (rest : List BusBlock) : Nat :=
  addScaledP ((fc.1.getD b.owner []).getD k {}) (blockBuildP b).2.1 ((fc.2.getD b.owner []).getD k 0) +
    blocksP k (blockStep k fc b) rest

/-- **`AsForm`, label 3014**: `forms[owner][side].add_scaled(&block_form, selector)` in side `k`'s block `j` (`b`), a
boundary before the call's `set x1` (the next part sets the return address and calls at 3015): the target (the forms'
row of `b`'s owner, form `k`, at its capacity in `capsTo`) and the block's form at `sp + 0x520` (owning `bfb`, capacity
`partialCap b |coords|`), with the block loop's state: `j` at `x23`, the block at `x8`, the partial total `pr` at
`sp + 0x198` and `x25`, the selector at `sp + 0x1a8`, `sp + 0x1a0`; the forms `fj` before the block. The top within
the block's `add_scaled` and the rest (`asFormP`). -/
structure AsForm (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole))
    (bfm bt bfb : List Hole) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form))
    (ts : List E) (S : SideVals) (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  self : regs .x10 = m.getMem (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * b.owner + 8)) +
    BitVec.ofNat 64 (24 * k) ∧ m.getMem (regs .x10) = BitVec.ofNat 64 (((capsTo l k j).getD b.owner []).getD k 0)
  other : regs .x11 = spOf R0 + 0x520#64 ∧ m.getMem (regs .x11) = BitVec.ofNat 64 (partialCap b b.coordinates.length)
  weight : (regs .x12, regs .x13) = Model.limbs (S.tsel.getD j 0)
  pre : ∃ own τ, AddScaledPre ((fj.getD b.owner []).getD k {}) (Model.blockFormRust b
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) live own τ regs m
  sd : SideHd env R0 m0 regs m l
  block : (sideBlocks l k)[j]? = some b
  bptr : regs .x8 = m.getMem (spOf R0 + 0x168#64) + BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j)
  blk : regs .x23 = BitVec.ofNat 64 j ∧ j < min S.tsel.length (sideBlocks l k).length
  part : (m.getMem (spOf R0 + 0x198#64), regs .x25) = Model.limbs pr
  sel : (m.getMem (spOf R0 + 0x1a8#64), m.getMem (spOf R0 + 0x1a0#64)) = Model.limbs (S.tsel.getD j 0)
  form : FormAtH m (spOf R0 + 0x520#64) (Model.blockFormRust b (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) bfb
  loop : LoopAt env R0 m0 m l k (min S.tsel.length (sideBlocks l k).length) S
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fj (capsTo l k j) bfm
  totals : TotalsAt R0 m ts bt
  perm : live.Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ++ bfb ++ live0)
  allocator : ∃ τ, HeapPre env.alloc live [] τ m
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧
    τ + asFormP k ((sideBlocks l k).take j |>.foldl (blockStep k) (fcAt l k)) b ((sideBlocks l k).drop (j + 1)) +
      alignSize (4 * GenF.Layouts.E.byteSize) ≤ τ0 + spentTo l bc (18 + k)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)
  blk_owner : ¬ fs.length ≤ b.owner
  blk_side : ¬ (fs.getD b.owner []).length ≤ k
  blk_coords : ¬ (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b.coordinates.length

/-- **`Pw`, label 3156** (the loop's exit and its skip at `log_rows = 0` meet), inside side `k`'s block `j` (`b`):
the block loop's state (`BInv`'s, the forms past block `j`'s `add_scaled`) without its registers, which the block
keeps in the frame: `j` at `sp + 0x190`, the partial total `pr` at `sp + 0x198`, `sp + 0x188`, the block's selector
at `sp + 0x1a8`, `sp + 0x1a0`, its form at `sp + 0x520` (owning `bfb`); `padding_weight`'s low part as `x21` and
`x21 xor x22`, the owner at `x13` and `x10 = 16 * owner`, `rows` and `log_rows` at `x12`, `x11`. -/
structure Pw (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt bfb : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals)
    (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  block : (sideBlocks l k)[j]? = some b
  low : (regs .x21, regs .x21 ^^^ regs .x22) = Model.limbs ((V.mid.pt.take b.logRows).zipIdx.foldl
    (fun pad (rk : E × ℕ) => (1 + Model.bitE (BitVec.ofNat 64 b.rows) rk.2) * rk.1 +
      (1 + Model.bitE (BitVec.ofNat 64 b.rows) rk.2 + rk.1) * pad) 1)
  owner : regs .x13 = BitVec.ofNat 64 b.owner ∧ regs .x10 = BitVec.ofNat 64 (16 * b.owner)
  rows : regs .x12 = BitVec.ofNat 64 b.rows ∧ regs .x11 = BitVec.ofNat 64 b.logRows
  blk : m.getMem (spOf R0 + 0x190#64) = BitVec.ofNat 64 j ∧ j < min S.tsel.length (sideBlocks l k).length
  part : (m.getMem (spOf R0 + 0x198#64), m.getMem (spOf R0 + 0x188#64)) = Model.limbs pr
  sel : (m.getMem (spOf R0 + 0x1a8#64), m.getMem (spOf R0 + 0x1a0#64)) = Model.limbs (S.tsel.getD j 0)
  form : FormAtH m (spOf R0 + 0x520#64) (Model.blockFormRust b (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) bfb ∧
    m.getMem (spOf R0 + 0x520#64) = BitVec.ofNat 64 (partialCap b b.coordinates.length)
  loop : LoopAt env R0 m0 m l k (min S.tsel.length (sideBlocks l k).length) S
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m (blocksTo l V.mid.pt k (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1)) bfm
  totals : TotalsAt R0 m ts bt
  perm : live.Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ++ bfb ++ live0)
  allocator : ∃ τ, HeapPre env.alloc live [] τ m
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧
    τ + blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
      alignSize (4 * GenF.Layouts.E.byteSize) ≤ τ0 + spentTo l bc (18 + k)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)
  blk_owner : ¬ fs.length ≤ b.owner
  blk_side : ¬ (fs.getD b.owner []).length ≤ k
  blk_coords : ¬ (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b.coordinates.length
  blk_table : ¬ l.tables.length ≤ b.owner
  blk_rows : ¬ V.mid.pt.length < b.logRows

/-- **`EvCall`, label 3253**: `block_form.evaluate(&tables[owner].padding)` in side `k`'s block `j` (`b`), a
boundary before the call's `set x1` (the next part sets the return address and calls at 3254): the form at
`sp + 0x520`, the table at `x19` (its padding at `x11`, `x12`), the selector times `padding_weight` in `x9`, `x20`,
with `Pw`'s frame state (the forms past the block's `add_scaled`). -/
structure EvCall (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole))
    (bfm bt bfb : List Hole) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form))
    (ts : List E) (S : SideVals) (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  self : regs .x10 = spOf R0 + 0x520#64
  cols : regs .x19 = blocksPtr R0 m0 GenF.Layouts.Layout.tables +
      BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * b.owner) ∧
    regs .x11 = m.getMem (regs .x19 + 8#64) ∧
    regs .x12 = BitVec.ofNat 64 (l.tables.getD b.owner default).padding.length
  pre : ∃ bs', FormEvalPre env (Model.blockFormRust b (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding bs' regs m
  sd : SideHd env R0 m0 regs m l
  block : (sideBlocks l k)[j]? = some b
  weight : (regs .x9, regs .x20) = Model.limbs (S.tsel.getD j 0 *
    Model.paddingWeightRust (V.mid.pt.take b.logRows) (BitVec.ofNat 64 b.rows))
  blk : m.getMem (spOf R0 + 0x190#64) = BitVec.ofNat 64 j ∧ j < min S.tsel.length (sideBlocks l k).length
  part : (m.getMem (spOf R0 + 0x198#64), m.getMem (spOf R0 + 0x188#64)) = Model.limbs pr
  form : FormAtH m (spOf R0 + 0x520#64) (Model.blockFormRust b (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) bfb
  loop : LoopAt env R0 m0 m l k (min S.tsel.length (sideBlocks l k).length) S
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m (blocksTo l V.mid.pt k (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1)) bfm
  totals : TotalsAt R0 m ts bt
  perm : live.Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ++ bfb ++ live0)
  allocator : ∃ τ, HeapPre env.alloc live [] τ m
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧
    τ + blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
      alignSize (4 * GenF.Layouts.E.byteSize) ≤ τ0 + spentTo l bc (18 + k)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)
  blk_owner : ¬ fs.length ≤ b.owner
  blk_side : ¬ (fs.getD b.owner []).length ≤ k
  blk_coords : ¬ (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b.coordinates.length
  blk_table : ¬ l.tables.length ≤ b.owner
  blk_rows : ¬ V.mid.pt.length < b.logRows

end Rv64mc.ProofF.Bus.VerifyBusBalance
