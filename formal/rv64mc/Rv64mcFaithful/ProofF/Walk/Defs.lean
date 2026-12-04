/-
  Rv64mcFaithful.ProofF.Walk.Defs

  **`walk`'s contract on the faithful image** (`verifier::walk(bytecode, public_input, proof, checked)`, lifted as
  `GenF.Idx.Verifier.Walk`; `verify_execution` is inlined in `main`, which calls it with `checked = true`). Statement
  only: wave E1 proves it.

  **Shape** (lead's decision for E0): the total contract with exact stops, `ContractXTH`, at peak and drift `walkP`
  (`Walk/Stages.lean`) and `Fail := walkFail`. A run stops (`a0 = 2`) only without `Room` for `walkP` or where
  `walkFail` holds, and every return carries `¬ walkFail` in `WalkPost`, so a run where `walkFail` holds never
  returns: the stop is exact both ways. `WalkC.toH` gives the no-abort form `ContractH` under `Room` and `¬ walkFail`.
  The total form keeps the budget's sufficiency (`walkP_le`) and `walkFail`'s unreachability off the soundness path:
  `main` calls `walk` with no room argument.

  **Arguments** (`a0` to `a4`): the result's slot (80 bytes), `&Bytecode`, `&[u8; 32]`, `&Proof`, `checked = 1`.
  The slot and the three headers lie in the caller's stack (`OnCallerStack`), 8-aligned, the slot apart from each
  header; the bytecode's and the proof's buffers are live heap blocks (`bbs`, `pbs`, disjoint). `bc.len < 2^64`
  (`BytecodeAtH` reads the length only modulo `2^64`; `Bus/Obligations/NewLen.lean` gives it from `Bytecode::new`).

  **Post, two-sided** (`WalkPost`): `¬ walkFail`, and by cases on `Model.verifyExecutionRust bc pi pf`: `some s`
  gives `SummaryAtH` of `s` in the slot owning `bufs`, fresh, the live set `bufs ++ live` up to order; `none` gives
  the `Err` niche in the slot's first word and the live set as at entry (no verdict reads the variant: `main`
  branches on the tag alone). It writes its stack, the slot, the allocator's static and the heap outside the live blocks.

  ## Main definitions

  * `OnCallerStack`, `WalkPre`, `WalkPost`, `WalkOut`, `WalkC`

  ## Main results

  * `WalkC.toH`
-/

import Rv64mcFaithful.ProofF.Walk.Stages
import Rv64mcFaithful.ProofF.Shared.Repr.Walk

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Compile
  Rv64mc.ProofF.Shared
open Rv64mc.ProofF.BytecodeNew (BytecodeAtH)
open Rv64mc.Spec.Transcript (Apart)

/-- **`n` bytes at `a` in the caller's stack**, at or above the callee's `sp` and below the stack's top, 8-aligned. -/
def OnCallerStack (sp a : Word) (n : Nat) : Prop :=
  sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000 ∧ a.toNat % 8 = 0

/-- **`walk`'s precondition** on the bytecode `bc` owning `bbs`, the public input `pi` and the proof `pf` owning
`pbs`: see the module docstring. -/
def WalkPre (env : EnvH) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (bbs pbs : List Hole)
    (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧ regs .x14 = 1#64 ∧
    OnCallerStack (regs .x2) (regs .x10) GenF.Layouts.ResultSummary.byteSize ∧
    OnCallerStack (regs .x2) (regs .x11) GenF.Layouts.Bytecode.byteSize ∧
    OnCallerStack (regs .x2) (regs .x12) GenF.Layouts.Digest.byteSize ∧
    OnCallerStack (regs .x2) (regs .x13) GenF.Layouts.Proof.byteSize ∧
    Apart (regs .x10) GenF.Layouts.ResultSummary.byteSize (regs .x11) GenF.Layouts.Bytecode.byteSize ∧
    Apart (regs .x10) GenF.Layouts.ResultSummary.byteSize (regs .x12) GenF.Layouts.Digest.byteSize ∧
    Apart (regs .x10) GenF.Layouts.ResultSummary.byteSize (regs .x13) GenF.Layouts.Proof.byteSize ∧
    BytecodeAtH m (regs .x11) bc bbs ∧ bc.len < 2 ^ 64 ∧
    DigestAtH m (regs .x12) pi ∧
    ProofAtH env m (regs .x13) pf pbs ∧
    (bbs ++ pbs).Nodup ∧ ∀ b ∈ bbs ++ pbs, b ∈ live ∧ InHeapB env b

/-- **`walk`'s postcondition, two-sided** on `Model.verifyExecutionRust bc pi pf`, with `¬ walkFail` (the stop's
other half). -/
def WalkPost (env : EnvH) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (live _own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) :
    Prop :=
  ¬ walkFail bc pi pf ∧
    match Model.verifyExecutionRust bc pi pf with
    | some s => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live ∧ InHeapB env b) ∧
        bufs.Nodup ∧
        SummaryAtH m' (regs .x10) s bufs
    | none => live'.Perm live ∧
        m'.getMem (regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultSummary.Err.tag

/-- What `walk` writes besides its stack, the allocator's static and the heap: the result's slot. -/
def WalkOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultSummary.byteSize

/-- **The contract of `walk`**, function `i` of `p` with `need` bytes of stack, for every bytecode, public input and
proof: `ContractXTH` owning nothing, peak and drift `walkP`, stopping (`a0 = 2`) only without `Room` for `walkP` or
where `walkFail` holds. -/
def WalkC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (bbs pbs : List Hole),
    ContractXTH env p i need (WalkPre env bc pi pf bbs pbs) (WalkPost env bc pi pf) WalkOut
      (fun _ _ => walkP bc pi pf) (fun _ _ => walkD bc pi pf) (fun _ _ _ _ _ => walkFail bc pi pf)

/-- **The no-abort form**: under `Room` for `walkP` and where `walkFail` does not hold, `walk` returns. -/
theorem WalkC.toH {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : WalkC env p i need)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (bbs pbs : List Hole) :
    ContractH env p i need
      (fun live own τ regs m => WalkPre env bc pi pf bbs pbs live own τ regs m ∧ ¬ walkFail bc pi pf)
      (WalkPost env bc pi pf) WalkOut (fun _ _ => walkP bc pi pf) (fun _ _ => walkD bc pi pf) :=
  ContractXTH.toH (h bc pi pf bbs pbs)

/-- info: 'Rv64mc.ProofF.Walk.WalkC.toH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WalkC.toH

end Rv64mc.ProofF.Walk
