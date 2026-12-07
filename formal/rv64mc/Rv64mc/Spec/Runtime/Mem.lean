/-
  Rv64mc.Spec.Runtime.Mem

  The memory the C memory functions the image calls (`memcpy`, `memmove`, `memset`, `memcmp`, each a tail call of
  `compiler_builtins`' own) touch, on bytes (`getByte`, riscv-zkvm's byte of its doubleword). A function that writes
  `[dst, dst + n)` may write the doublewords that hold it (`DwordsOf`; for a copy, `CopyOut`). `memcpy` and `memmove`
  keep scratch in a stack slot below the stack pointer at entry and leave it changed, so a copy keeps only the bytes
  apart from the stack below the stack pointer (`OffStack`). `memcmp` returns `memcmpVal` of the bytes it reads
  (`bytesFrom`).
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
