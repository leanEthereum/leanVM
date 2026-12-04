/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Defs

  **The contract of `Bytecode::evaluate(&self, point) -> Result<E, VerifierError>`** (wave B2, frozen for B3), the
  Model's `evaluateRust` (legacy `Spec/Bytecode/Evaluate.lean`). Its arguments: the result's slot (`a0`, 24 bytes,
  `GenF.Layouts.ResultE`), the bytecode (`a1`, `BytecodeAtH`, P1's), the point's pointer and length (`a2`, `a3`). It
  checks the size first (`point.len() < 64` and `len = 2^point.len()`, else `Err(MultilinearSize)` with nothing
  allocated); then calls `eq_kernel` (F's `EqKernelC`) on the low `min(len, 14)` coordinates and on the rest, sums each
  block's members against the low table (`clmul`, F's `ClmulC`, for the word products), weighs the blocks by the high
  table, writes `Ok`, then frees both tables. Scoped: it frees what it allocates and nothing it is given.

  **Its panic.** `low_weights[i]` is bounds-checked: a position at or past the low table's `2^min(n, 14)` entries,
  in a block the zip with the high table reaches, panics, where the Model's `getD` falls back (`EvaluateFail`; a
  bytecode `Bytecode::new` built has none, which the caller shows from its Model). The stop is `ScopedXTH`'s.

  **`Pre`.** The slot 8-aligned, in a window, on the caller's stack or in a block in use (`SlotH`, F's; `Ok` is
  stored before both tables are freed, harmless: a free writes only inside its block). The bytecode's 64-byte
  header readable across the allocations (`ReadAtH`: `verify_bus_balance` passes `layout.bytecode`), `BytecodeAtH`
  owning `bbs`, each block in use and 8-aligned (its words and positions are read with aligned loads), its `len`
  below `2^64` (`BytecodeAtH` gives only the word `len mod 2^64`, which the size check compares; `Bytecode::new`'s
  `len` is its word count, `newRust_len_lt`). The point a slice (`ESliceH`) kept by the call (`KeptH`), as
  `EqKernelC` asks.

  **`Post`.** No panic, and the Model's `Result` at the slot (`ResultEAt`); the live set as it was (`ScopedXTH`).

  ## Main definitions

  * `lowLog`, `evaluateP`, `EvaluatePre`, `EvaluateFail`, `EvaluatePost`, `EvaluateC`
-/

import Rv64mcFaithful.ProofF.Bus.Pending
import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mc.Model.Bytecode

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.ProofF.BytecodeNew (BytecodeAtH)
open LeanVM.Parameters

/-- The low coordinates' count, `min(n, BLOCK_LOG)`. -/
def lowLog (n : Nat) : Nat := min n Model.blockLog

/-- The size check: fewer than `64` coordinates and `len = 2^n`. -/
def SizeOk (bc : Model.BytecodeRust) (n : Nat) : Prop := n < 64 ∧ bc.len = 2 ^ n

/-- **The peak** for a point of `n` coordinates: both tables (`eqKernelP` each, the low table live while the high one
is built) where the size check passes; nothing otherwise. -/
def evaluateP (bc : Model.BytecodeRust) (n : Nat) : Nat :=
  if n < 64 ∧ bc.len = 2 ^ n then eqKernelP (lowLog n) + eqKernelP (n - lowLog n) else 0

/-- **The precondition**: the slot (`SlotH`); the bytecode `bc` at `a1` (`ReadAtH` header, `BytecodeAtH` owning
`bbs`, each block in use and 8-aligned, `len` below `2^64`); the point `pt` (`ESliceH`, `KeptH`). -/
def EvaluatePre (env : EnvH) (bc : Model.BytecodeRust) (bbs : List Hole) (pt : List E) (live : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  SlotH live [] (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧
    ReadAtH live (regs .x2) (regs .x11) GenF.Layouts.Bytecode.byteSize ∧ BytecodeAtH m (regs .x11) bc bbs ∧
    bc.len < 2 ^ 64 ∧ (∀ b ∈ bbs, b ∈ live ∧ b.addr % 8 = 0) ∧ ESliceH env (regs .x2) (regs .x12) (regs .x13) pt m ∧
    KeptH env live [] (regs .x2) (regs .x12) (GenF.Layouts.E.byteSize * pt.length)

/-- **The panic**: the size check passes, and a position in a block the zip with the high table reaches lies at or
past the low table's `2^lowLog n` entries (`low_weights[i]`; the Model's `getD` falls back). -/
def EvaluateFail (bc : Model.BytecodeRust) (pt : List E) : Prop :=
  SizeOk bc pt.length ∧ ∃ blk ∈ bc.blocks.take (2 ^ (pt.length - lowLog pt.length)), ∃ mb ∈ blk, ∃ i ∈ mb.2,
    2 ^ lowLog pt.length ≤ i.toNat

/-- **The postcondition**: no panic; the Model's result at the slot, an `Err`'s payload a `VerifierError`
variant (`ErrWordOk`). -/
def EvaluatePost (bc : Model.BytecodeRust) (pt : List E) (_live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  ¬ EvaluateFail bc pt ∧ Spec.Transcript.ResultEAt m' (regs .x10) (Model.evaluateRust bc pt) ∧
    (Model.evaluateRust bc pt = none → ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0))

/-- **The exact-stop scoped contract of `Bytecode::evaluate`** (owner B2/B3). -/
def EvaluateC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc bbs pt, ScopedXTH env p i need (EvaluatePre env bc bbs pt) (EvaluatePost bc pt)
    (SlotOut GenF.Layouts.ResultE.byteSize) (fun _ _ => evaluateP bc pt.length)
    (fun _ _ _ _ => EvaluateFail bc pt)

end Rv64mc.ProofF.Bytecode.Evaluate
