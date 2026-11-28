/-
  Rv64mc.Proof.MainT.Cuts

  The first cuts of `main`'s total proof and its first part. Template label `k` is program counter `2 k`; the stack
  pointer is `sp top = top - 416`, the frame word `sp + o` written `top + (2^64 - 416 + o)`. The reader `Input` lies
  at `sp + 0x48` (pointer, words left), `Bytecode::new` (215) writes its result at `sp + 0xe8`.

  * `I14` (pc 28): the prologue done, `a0` the input's length.
  * `I28` (pc 56): after `Bytecode::new`: the reader `ReaderB`, past the bytecode's words; the result the error niche or a
    vector of blocks (`BlocksT`).

  ## Main definitions

  * `MCtx`, `MPart`, `I14`, `I28`, `NewPreE`

  ## Main results

  * `newEx`, `s14`
-/

import Rv64mc.Proof.MainT.Base
import Rv64mc.Proof.WalkT.Cuts
import Rv64mc.Proof.Bytecode.BytecodeNewPartsT
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Final.MainSpecT
import Rv64mc.Gen.Tmpl.Main

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- `main`'s saved slots: `SavedT.MemOk` writing nothing of the caller's, the thirteen slots below `top`. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (fun _ => False) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
      regs .x25, regs .x26, regs .x27] m M

/-- The stack pointer in the body: `top - 416`. -/
abbrev sp (top : Word) : Word := top + 18446744073709551200#64

/-- **The entry's facts**: `MainPre` on some input words, the heap's end the guest's. -/
def MCtx (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ words : List Word, MainPre env words regs m ∧ env.heapEnd = 0x78000000#64

/-- **A part of `main`**: from `I` at `pc`, given the entry's facts and that the run is total from each end cut. -/
def MPart (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (pc : Nat) (I : Inv) (outs : List (Nat × Inv)) :
    Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    MCtx env regs m → (∀ o ∈ outs, Goes env p i Q ret top rest regs m o.1 o.2) →
    Goes env p i Q ret top rest regs m pc I

/-- Label 14 (pc 28), the prologue done: the length in `a0`. -/
def I14 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x10 = regs .x10 ∧ Mem env ret top regs m M

/-- Label 28 (pc 56), after `Bytecode::new`: the reader `ReaderB` at `sp + 0x48`; the result at `sp + 0xe8` the error
    niche, or a vector of blocks. -/
def I28 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ Mem env ret top regs m M ∧ Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) M ∧
    (M.getMem (top + 18446744073709551432#64) = 18446744073709551615#64 ∨
      (VecT env M (top + 18446744073709551432#64) 24 ∧
        BlocksT env M (vecPtr M (top + 18446744073709551432#64)) (vecLen M (top + 18446744073709551432#64)).toNat))

/-- `Bytecode::new`'s precondition for some words. -/
def NewPreE (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ ws, Bytecode.BytecodeNewT.PreT env ws regs m

/-- **`Bytecode::new`'s contract for some words.** -/
theorem newEx {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Bytecode.BytecodeNewT.SpecT env p j need) :
    HoldsT env p j need (NewPreE env) (Bytecode.BytecodeNewT.PostT env) (Spec.Whir.SretOut 64) AbortStop := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨h1, h2, h3, h4, ⟨ws, h5⟩, h6⟩, h7⟩ := hpre
  exact h ws Q ret top rest regs m ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ hstop hk

end Rv64mc.Proof.MainT
