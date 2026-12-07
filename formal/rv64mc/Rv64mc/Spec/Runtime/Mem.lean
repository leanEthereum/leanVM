/-
  Rv64mc.Spec.Runtime.Mem

  The contracts of the C memory functions the image calls (`memcpy`, `memmove`, `memset`, `memcmp`, each a tail
  call of `compiler_builtins`' own), on bytes: `getByte`, riscv-zkvm's byte of its doubleword. A function that
  writes `[dst, dst + n)` may write the doublewords that hold it (`DwordsOf`), and keeps every byte outside it
  (`ByteFrame`).

  `memcpy` and `memmove` do not keep it: both keep scratch in a stack slot below the stack pointer at entry
  (`memcpy`'s `load_aligned_partial` assembles a partial word there when the source is not 8-byte aligned against
  the destination; `memmove` saves `s0` there) and leave it changed (`Table/CopyScratch.lean`). So a copy keeps every
  byte outside the destination and apart from the stack below the stack pointer (`CopyPost`, `OffStack`), which is
  all a caller can read afterwards, and its source and destination must lie apart from that stack, the destination
  also apart from the static data and `NEXT` (`CopyApart`): the caller's objects, at or above its stack pointer or
  below `NEXT`.
-/

import Rv64mc.Core.Repr

namespace Rv64mc.Spec.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- The doublewords that hold the bytes `[a, a + n)`. -/
def DwordsOf (a : Word) (n : Nat) (b : Word) : Prop := InRange (alignToDword a) (n + a.toNat % 8) b

/-- The bytes `[a, a + n)` lie below the stack's limit or at or above `sp`: apart from the stack below `sp`. -/
def OffStack (env : Env) (sp a : Word) (n : Nat) : Prop :=
  a.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat

/-! ## `memcpy`, `memmove` -/

/-- What a copy may write: the doublewords of its destination. -/
def CopyOut (regs : Reg → Word) (_m : MachineState) : Word → Prop := DwordsOf (regs .x10) (regs .x12).toNat

/-! ## `memcmp` -/

/-- What `memcmp` returns on two byte strings: the difference of the first two bytes that differ, as `u8`s
    widened, or zero. -/
def memcmpVal : List (BitVec 8) → List (BitVec 8) → Word
  | x :: xs, y :: ys => if x = y then memcmpVal xs ys else x.setWidth 64 - y.setWidth 64
  | _, _ => 0

/-- The `n` bytes from `a`. -/
def bytesFrom (m : MachineState) (a : Word) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun k => m.getByte (a + BitVec.ofNat 64 k)

end Rv64mc.Spec.Runtime
