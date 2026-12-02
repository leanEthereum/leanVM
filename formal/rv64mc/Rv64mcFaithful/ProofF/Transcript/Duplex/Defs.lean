/-
  Rv64mcFaithful.ProofF.Transcript.Duplex.Defs

  The cut points of `Sponge::duplex`'s proof on the faithful image (`Rv64mc.GenF.Verifier.Transcript.Sponge.Duplex`,
  70 instructions at `0x80008f50`, a frame of `0xe0` bytes). Label `N` is the instruction at `0x80008f50 + 4N`, the
  executor's program counter `2N`. `top` is the entry's stack pointer, `sp = top - 0xe0` the function's, `a` the
  sponge's pointer (the entry's `a0`, kept in `s0`, and `a + 24`, its state, in `s1`).

  The prologue saves `ra`, `s0`, `s1` at `top - 8`, `top - 16`, `top - 24` (`Kept`). `memcpy` copies the state's
  200 bytes to the buffer at `sp` and `memset` zeroes its first 128 (to label 16, `Filled`: the buffer's lanes the
  rate's zeros and the state's capacity); the waiting scalars' lanes are written over it (to label 50, `Laned`: the
  buffer holds `Model.duplexLanes r`); `keccak_f` permutes the buffer, `memcpy` copies it back to the state and the
  count is cleared.

  ## Main definitions

  * `spongeW`, `Ctx`, `SRegs`, `Kept`, `Filled`, `Laned`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mc.GenF.Tmpl.Verifier.Transcript.Sponge.Duplex
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.Proof.Transcript.Bytes
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Transcript.Duplex

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Spec.Transcript (SpongeAt)

/-- The sponge's `328` bytes from `a`, as a write set. -/
def spongeW (a b : Word) : Prop := a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + GenF.Layouts.Sponge.byteSize

/-- **The entry's facts every part reads**: the windows, the frame's room, the sponge at `a` 8-aligned, apart from
the function's stack, in a window, and in the caller's stack or in the heap below the static data. -/
structure Ctx (env : EnvH) (top a : Word) (m : MachineState) : Prop where
  win : WindowsH env top m
  room : env.stackLimit.toNat + 224 ≤ top.toNat
  al : top.toNat % 16 = 0
  aal : a.toNat % 8 = 0
  sep : top.toNat ≤ a.toNat ∨ a.toNat + 328 ≤ env.stackLimit.toNat
  hi : a.toNat + 328 ≤ 0xc0000000
  dw : top.toNat ≤ a.toNat ∨ (env.alloc.bottom ≤ a.toNat ∧ a.toNat + 328 ≤ env.alloc.top)

/-- The callee-saved registers `s2` to `s11` as at the entry (the function never writes them). -/
def SRegs (regs R : Reg → Word) : Prop :=
  R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- **What every cut keeps since the entry**: the saved registers' slots, the frame over the contract's write set,
the static data and the code map. -/
def Kept (env : EnvH) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  M.getMem (top + 0xfffffffffffffff8#64) = ret ∧ M.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
    M.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ FrameW (StackW env top (spongeW (regs .x10))) m M ∧
    env.Static M ∧ M.code = m.code

/-- **After `memcpy` and `memset`** (label 16): the sponge `r` unchanged, the buffer at `sp` the state's lanes with
the rate's sixteen zeroed. -/
def Filled (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Model.SpongeRust)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ R .x2 = top + 0xffffffffffffff20#64 ∧ R .x8 = regs .x10 ∧
    R .x9 = regs .x10 + 24#64 ∧ SRegs regs R ∧ SpongeAt M (regs .x10) r ∧
    ∀ k < 25, M.getMem (top + 0xffffffffffffff20#64 + BitVec.ofNat 64 (8 * k)) =
      if k < 16 then 0#64 else r.state.getD k 0

/-- **Before the permutation** (label 50): the sponge `r` unchanged, the buffer at `sp` holds `duplexLanes r`. -/
def Laned (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Model.SpongeRust)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ R .x2 = top + 0xffffffffffffff20#64 ∧ R .x8 = regs .x10 ∧
    R .x9 = regs .x10 + 24#64 ∧ SRegs regs R ∧ SpongeAt M (regs .x10) r ∧
    ∀ k < 25, M.getMem (top + 0xffffffffffffff20#64 + BitVec.ofNat 64 (8 * k)) = (Model.duplexLanes r).getD k 0

end Rv64mc.ProofF.Transcript.Duplex
