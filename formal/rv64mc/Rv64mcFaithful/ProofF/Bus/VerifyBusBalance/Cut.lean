/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Cut

  **The cut predicates of `verify_bus_balance`'s front** (wave B2): the bus grind, the weights and `beta`, the GKR's
  entry, its loop head and its exit. Label `N` is the instruction at `0x80019220 + 4N`. Throughout, `R0` and `m0` are
  the entry's registers and memory, `live0` its live set; `sp = R0 .x2 - 0x5d0` is the function's stack pointer, `res`,
  `la`, `ta` the entry's `a0`, `a1`, `a2`. Each cut is a structure whose fields are the conjuncts the Python twin
  (`campaign/faithful/contract-fuzz/contracts/bus_b2_cuts.py`, `CUTS`) checks one by one, in the same order and
  under the same names. The Model's values at a cut are the structure's parameters, pinned by its `model` field.

  **The write set** (`VW`): the stack below the callee-saved area (`sp + 0x568`), the allocator's static, the heap
  outside the entry's blocks, the slot and the transcript. Every cut carries `FrameW (VW ..) m0 m`.

  **The cuts**: `Grd` (label 71, after `grind_check`), `Wts` (534, after `samples(16)` and `sample`), `Gkr0` (619,
  after `shared` and `count`), `GInv` (686, the loop's head with `layer > 0`: one of `gkrHeads`), `GkrOut` (2071,
  the loop done), `MlCall` (1857 and 1903, the `multilinear_eval` calls). The cuts after the GKR (the memory and
  bytecode claims, the bytecode sumcheck and evaluation, the fingerprints and the three sides) are open: the map's
  section 9 lists them.

  ## Main definitions

  * `busDepth`, `grdRun`, `wtsRun`, `gkr0Run`, `gkrHeads`, `VW`, `EsAt`, `BufLive`
  * `Grd`, `Wts`, `GkrSlots`, `Gkr0`, `GInv`, `GkrOut`, `MlCall`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Defs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open LeanVM.Parameters LeanVM.Protocol.Verifier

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

/-! ## The frame -/

/-- **The function body's write set**: its stack below the callee-saved area, the allocator's static, the heap
outside the entry's blocks `E`, the slot at `res` and the transcript at `ta`. -/
def VW (env : EnvH) (sp res ta : Word) (E : List Hole) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x568) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat) ∨
    (res.toNat ≤ a.toNat ∧ a.toNat < res.toNat + GenF.Layouts.ResultBusResult.byteSize) ∨
    (ta.toNat ≤ a.toNat ∧ a.toNat < ta.toNat + GenF.Layouts.Transcript.byteSize)

/-- `es` at `a`, an `E` (two limbs) every 16 bytes. -/
def EsAt (M : MachineState) (a : Word) (es : List E) : Prop :=
  ∀ k (hk : k < es.length), EAtH M (a + BitVec.ofNat 64 (16 * k)) (Model.limbs es[k])

/-- **A `Vec<E>`'s buffer of capacity `cap` holding `n` in use**, none where `cap = 0`. -/
def BufLive (live : List Hole) (ptr : Word) (n cap : Nat) : Prop :=
  cap = 0 ∨ ({ addr := ptr.toNat, size := alignSize (16 * cap) } : Hole) ∈ live ∧ n ≤ cap

/-- The function's stack pointer, from the entry's. -/
abbrev spOf (R0 : Reg → Word) : Word := R0 .x2 - 0x5d0#64

/-! ## The cuts -/

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **`Grd`, label 71**: after the bus grind, at `tg`. -/
structure Grd (tg : Model.TState) : Prop where
  sp : regs .x2 = spOf R0
  frame : FrameW (VW env (spOf R0) (R0 .x10) (R0 .x12) live0) m0 m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : regs .x23 = BitVec.ofNat 64 l.logMemory
  lb : regs .x8 = BitVec.ofNat 64 l.logBytecode
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  transcript : TranscriptAtH env m (R0 .x12) tg bs
  model : (grdRun l).run t = some ((), tg)

/-- The weights' `Vec` at `sp + 0x2c0`, capacity 16, its buffer in use. -/
def WeightsAt (w : List E) : Prop :=
  ∃ wb, EVecAtH m (spOf R0 + 0x2c0#64) (w.map Model.limbs) wb ∧ (∀ b ∈ wb, b ∈ live) ∧
    m.getMem (spOf R0 + 0x2c0#64) = 16#64

/-- **`Wts`, label 534**: after the weights `w` and `beta` (`b`), at `tw`. -/
structure Wts (w : List E) (b : E) (tw : Model.TState) : Prop where
  sp : regs .x2 = spOf R0
  frame : FrameW (VW env (spOf R0) (R0 .x10) (R0 .x12) live0) m0 m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  beta : (regs .x14, regs .x15) = Model.limbs b
  weights : WeightsAt R0 live m w
  transcript : TranscriptAtH env m (R0 .x12) tw bs
  model : (wtsRun l).run t = some ((w, b), tw)

/-- What every GKR cut keeps in the frame: the transcript's address, the slot's, the layout's, the two logs, `beta`
and the weights. -/
structure GkrSlots (w : List E) (b : E) : Prop where
  ta : m.getMem (spOf R0 + 0x160#64) = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  beta : (m.getMem (spOf R0 + 0xf8#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs b
  weights : WeightsAt R0 live m w

/-- **`Gkr0`, label 619**: after `shared` (`sh`) and `count` (`ct`), at `tc`. -/
structure Gkr0 (w : List E) (b sh ct : E) (tc : Model.TState) : Prop where
  sp : regs .x2 = spOf R0
  frame : FrameW (VW env (spOf R0) (R0 .x10) (R0 .x12) live0) m0 m
  slots : GkrSlots l R0 live regs m w b
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  shared : (regs .x8, regs .x9) = Model.limbs sh
  count : (regs .x15, regs .x16) = Model.limbs ct
  transcript : TranscriptAtH env m (R0 .x12) tc bs
  model : (gkr0Run l).run t = some ((w, b, sh, ct), tc)

/-- **`GInv`, label 686**: the loop's head at layer `L > 0` with `vs` (at `x13`, three, capacity `x10`) and
`pt` (at `sp + 0x120`, capacity `sp + 0xc0`, length `x8`), at `ti`: a head of the Model's loop from `Gkr0`'s. -/
structure GInv (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E)
    (ti : Model.TState) : Prop where
  sp : regs .x2 = spOf R0
  frame : FrameW (VW env (spOf R0) (R0 .x10) (R0 .x12) live0) m0 m
  slots : GkrSlots l R0 live regs m w b
  count : (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  layer : regs .x12 = BitVec.ofNat 64 L
  values_len : regs .x11 = 3#64 ∧ vs.length = 3
  values : BufLive live (regs .x13) 3 (regs .x10).toNat ∧ EsAt m (regs .x13) vs
  point_len : regs .x8 = BitVec.ofNat 64 pt.length
  point : BufLive live (m.getMem (spOf R0 + 0x120#64)) pt.length (m.getMem (spOf R0 + 0xc0#64)).toNat ∧
    EsAt m (m.getMem (spOf R0 + 0x120#64)) pt
  transcript : TranscriptAtH env m (R0 .x12) ti bs
  model : (gkr0Run l).run t = some ((w, b, sh, ct), tc) ∧
    (L, vs, pt, ti) ∈ gkrHeads (busDepth l) [sh, sh, ct] [] tc

/-- **`GkrOut`, label 2071**: the loop done with `vs` (at `x23`, three, capacity `x18`) and `pt` (at
`sp + 0x120`, capacity `sp + 0xc0`, length `x8`), at `tg`: `Model.gkrLoopRust`'s value. -/
structure GkrOut (w : List E) (b sh ct : E) (tc : Model.TState) (vs pt : List E)
    (tg : Model.TState) : Prop where
  sp : regs .x2 = spOf R0
  frame : FrameW (VW env (spOf R0) (R0 .x10) (R0 .x12) live0) m0 m
  slots : GkrSlots l R0 live regs m w b
  count : (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  point_len : regs .x8 = BitVec.ofNat 64 pt.length
  point : BufLive live (m.getMem (spOf R0 + 0x120#64)) pt.length (m.getMem (spOf R0 + 0xc0#64)).toNat ∧
    EsAt m (m.getMem (spOf R0 + 0x120#64)) pt
  values_len : regs .x11 = 3#64 ∧ vs.length = 3
  values : BufLive live (regs .x23) 3 (regs .x18).toNat ∧ EsAt m (regs .x23) vs
  transcript : TranscriptAtH env m (R0 .x12) tg bs
  model : (gkr0Run l).run t = some ((w, b, sh, ct), tc) ∧
    (Model.gkrLoopRust (busDepth l) [sh, sh, ct] []).run tc = some ((vs, pt), tg)

/-- **`MlCall`, labels 1857 and 1903**: the GKR layer's `multilinear_eval(child, y)` calls (the first child, then the
loop over the other two), the child's evaluations `mle` at `(x11, x12)` and `y` at `(x13, x14)`. The result
(`ResultE`) at `sp + 0x3c0`, on this frame, apart from each nonempty input, in the form of track F's coming
`MultilinearEvalEPre` conjuncts, which the cut then discharges. -/
structure MlCall (mle pt : List E) : Prop where
  sp : regs .x2 = spOf R0
  frame : FrameW (VW env (spOf R0) (R0 .x10) (R0 .x12) live0) m0 m
  slot : regs .x10 = spOf R0 + 0x3c0#64
  lens : regs .x12 = BitVec.ofNat 64 mle.length ∧ regs .x14 = BitVec.ofNat 64 pt.length
  apart_mle : mle = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x11).toNat ∨
    (regs .x11).toNat + 16 * mle.length ≤ (regs .x10).toNat
  apart_pt : pt = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x13).toNat ∨
    (regs .x13).toNat + 16 * pt.length ≤ (regs .x10).toNat

end Rv64mc.ProofF.Bus.VerifyBusBalance
