/-
  Rv64mc.Proof.WalkT.Base

  The total contract of `verifier::walk(bytecode, public_input, proof) -> Result<Summary, VerifierError>`
  (index 42, `checked` folded to `true`), and what its parts share. Passed the result's slot (`a0`, an 80-byte
  `Result<Summary, VerifierError>` in a caller's frame), the `Bytecode` (`a1`, 64 bytes: its blocks a vector of
  24-byte headers at `+ 0`, each `Bytecode::new`'s (`BlocksT`), its Fiat-Shamir IV at `+ 32`), the public input
  (`a2`, 32 bytes) and the `Proof` (`a3`, 48 bytes: `ProofT`, its openings `OpeningsT`), it returns, writing nothing
  of its caller's but the result, or ends the run with `a0 = 2`. Safety only: its caller `verify_execution` (214)
  tail-calls it, and `main` (7) reads the result's first word only to return `0` or `1`, so the postcondition is
  `True`.

  The frame is `0x4f0` bytes (`sp = top - 1264`), thirteen saved words at `top - 8` to `top - 104` (`offs`). The
  transcript lives in the frame at `sp + 0x98` (`tr top`, 360 bytes); from `Transcript::new` on, the parts keep
  `BaseM`: `Mem`, the transcript `TranscriptAtT` and owned at `sp`, its proof the argument `a3`.

  ## Main definitions

  * `Out`, `BcT`, `Ctx`, `PreT`, `PostT`, `specT`, `offs`, `Mem`, `sp`, `tr`, `BaseM`

  ## Main results

  * `slots`
-/

import Rv64mc.Proof.Transcript.MerkleT
import Rv64mc.Proof.Bytecode.BlocksReprT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)

/-- What `walk` writes besides its stack and what it allocates: the result's 80 bytes. -/
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) Layouts.ResultSummary.byteSize b

/-- **The bytecode at `a`**, owned at `top`: its 64 bytes in a window and 8-byte aligned, its blocks (`+ 0`) a
    vector of 24-byte headers, each one's members `Bytecode::new`'s (`BlocksT`). What `verify_bus_balance` (48)'s
    `LayoutT` asks of the bytecode its `Layout` points to, and `Transcript::new` of the IV at `+ 32`. -/
def BcT (env : Env) (m : MachineState) (top a : Word) : Prop :=
  InWin env a Layouts.Bytecode.byteSize ∧ a.toNat % 8 = 0 ∧ env.Owned m top a Layouts.Bytecode.byteSize ∧
    VecT env m a 24 ∧ BlocksT env m (vecPtr m a) (vecLen m a).toNat

/-- **The entry's facts** at the stack top `top`: the result (`a0`, 80 bytes) in a window, 8-byte aligned, at or above
    `top` (a caller's frame object); the bytecode (`a1`) `BcT`; the public input (`a2`, 32 bytes) in a window and off
    the stack below `top`; the proof (`a3`) `ProofT`, owned, its openings `OpeningsT`. -/
structure Ctx (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  wS : InWin env (regs .x10) Layouts.ResultSummary.byteSize
  aS : (regs .x10).toNat % 8 = 0
  hS : top.toNat ≤ (regs .x10).toNat
  bc : BcT env m top (regs .x11)
  wI : inWindow (regs .x12) Layouts.Digest.byteSize = true
  oI : OffStack env top (regs .x12) Layouts.Digest.byteSize
  pT : ProofT env m (regs .x13)
  pO : env.Owned m top (regs .x13) Layouts.Proof.byteSize
  pM : OpeningsT env m (regs .x13)

/-- **The total precondition**: `Ctx` at the entry's stack pointer. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := Ctx env (regs .x2) regs m

/-- **The total postcondition**: nothing beyond `HoldsT`'s calling convention and frame. `verify_execution` (214)
    tail-calls `walk`, and `main` (7) only reads the result's first word, in its own frame. -/
def PostT (_env : Env) (_regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (_m' : MachineState) : Prop :=
  True

/-- **The total contract of `walk`**: `PreT` to `PostT`, writing at most `Out`, or ending the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

/-- The saved slots' offsets from `top`: `ra`, `s0` to `s11` at `top - 8` to `top - 104`. -/
abbrev offs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
    18446744073709551512#64]

/-- The saved slots lie in the `104` bytes below `top`. -/
theorem slots : SlotsIn 104 offs := slots_le

/-- What every part keeps of memory: `SavedT.MemOk` writing at most `Out`, with the thirteen saved slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Out regs m) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
      regs .x25, regs .x26, regs .x27] m M

/-- The stack pointer in the body: `top - 1264`. -/
abbrev sp (top : Word) : Word := top + 18446744073709550352#64

/-- The transcript's address: `sp + 0x98`, `top - 1112`. -/
abbrev tr (top : Word) : Word := top + 18446744073709550504#64

/-- **What the parts keep from `Transcript::new` on**: `Mem`, the transcript at `tr top` `TranscriptAtT` and owned
    at `sp top`, its proof the argument `a3`. -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (tr top) ∧ OwnedT env M (sp top) (tr top) ∧
    M.getMem (tr top + 328#64) = regs .x13

end Rv64mc.Proof.WalkT
