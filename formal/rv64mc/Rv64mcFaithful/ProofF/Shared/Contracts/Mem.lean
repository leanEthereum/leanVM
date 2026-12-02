/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Mem

  **Track T's frozen contracts of the C memory functions of the faithful image** (`waves.md` 2.3, wave T1): the
  argument predicates `ReadOk` (readable by a callee) and `DstOk` (writable: the heap or the caller's stack), and
  `memcpy`'s, `memset`'s, `memmove`'s and `memcmp`'s contracts. None reaches the allocator: each is a plain `HoldsTH`
  that never stops, writing its stack and its destination's doublewords, its write set in `StackW`'s form. At
  `n = 0` with an unaligned destination the write set `[dst / 8 * 8, dst)` is not empty though nothing is written: a
  harmless over-approximation (review wt1 R1-4).

  `ReadOk`, `DstOk` and `MemcpyGH` were first stated in `BytecodeNew/Cut.lean`, which exports them under their
  first names.

  ## Main definitions

  * `ReadOk`, `DstOk`, `OffFree`, `MemcpyGH`, `MemsetGH`, `MemmoveGH`, `MemcmpH`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff
open Rv64mc.Spec.Runtime (memcmpVal bytesFrom)

/-- **`n` bytes from `a` are readable** by a callee whose stack pointer is `sp`: their doublewords lie in a window
and outside the callee's own stack. -/
def ReadOk (env : EnvH) (sp a : Word) (n : Nat) : Prop :=
  n = 0 ∨ (inWindow (BitVec.ofNat 64 (a.toNat / 8 * 8)) ((a.toNat + n + 7) / 8 * 8 - a.toNat / 8 * 8) = true ∧
    ((a.toNat + n + 7) / 8 * 8 ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat / 8 * 8))

/-- **`n` bytes from `a` are writable** by a callee whose stack pointer is `sp`: their doublewords lie in the heap,
or in the caller's stack (at or above `sp`). -/
def DstOk (env : EnvH) (sp a : Word) (n : Nat) : Prop :=
  n = 0 ∨ (sp.toNat ≤ a.toNat / 8 * 8 ∧ (a.toNat + n + 7) / 8 * 8 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ a.toNat / 8 * 8 ∧ (a.toNat + n + 7) / 8 * 8 ≤ env.alloc.top)

/-- **`memcpy(dst, src, n)`, general**: the `n` bytes from `src` copied to `dst`, every other byte outside its stack
kept; it writes its stack and the doublewords from `dst` rounded down to `dst + n`, and never stops. Its arguments:
`src` readable, `dst` in the heap or the caller's stack, the two byte ranges apart. -/
def MemcpyGH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
      DstOk env (regs .x2) (regs .x10) (regs .x12).toNat ∧
      ((regs .x10).toNat + (regs .x12).toNat ≤ (regs .x11).toNat ∨
        (regs .x11).toNat + (regs .x12).toNat ≤ (regs .x10).toNat))
    (fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
        m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
      ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a)

/-- **`memset(dst, c, n)`, general**: the `n` bytes from `dst` are `c`'s low byte, every other byte outside its
stack kept; it writes its stack and the doublewords from `dst` rounded down to `dst + n`, and never stops. Its
argument: `dst` in the heap or the caller's stack. -/
def MemsetGH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => DstOk env (regs .x2) (regs .x10) (regs .x12).toNat)
    (fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
        m'.getByte (regs .x10 + BitVec.ofNat 64 k) = (regs .x11).truncate 8) ∧
      ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a)

/-- **`memmove(dst, src, n)`**: every byte of `[dst, dst + n)` the byte of `[src, src + n)` at the same offset before
the call (the ranges may overlap), every other byte outside its stack kept; it writes its stack and the doublewords
from `dst` rounded down to `dst + n`, and never stops. Its arguments: `src` readable, `dst` in the heap or the
caller's stack. -/
def MemmoveGH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
      DstOk env (regs .x2) (regs .x10) (regs .x12).toNat)
    (fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
        m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
      ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a)

/-- **`memcmp(a, b, n)`**: `a0` is `memcmpVal` of the `n` bytes from `a` and the `n` bytes from `b` (the difference
of the first two that differ, as `u8`s widened, or zero); it writes at most its stack (it writes nothing), in
`StackW`'s form so that a caller's `call_keep` matches it, and never stops. Its arguments: both
strings readable. -/
def MemcmpH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => ReadOk env (regs .x2) (regs .x10) (regs .x12).toNat ∧
      ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat)
    (fun regs m r' _ => r' .x10 =
      memcmpVal (bytesFrom m (regs .x10) (regs .x12).toNat) (bytesFrom m (regs .x11) (regs .x12).toNat))
    (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`[a, a + n)` safe from an allocating callee's allocations**: empty; or outside the heap and outside the
allocator's static (which every allocation writes); or inside a block in use (which the callee's `HeapW` keeps but
for its `Out`). A free hole may be handed out and overwritten. -/
def OffFree (env : EnvH) (live : List Hole) (a : Word) (n : Nat) : Prop :=
  n = 0 ∨
    ((a.toNat + n ≤ env.alloc.bottom ∨ env.alloc.top ≤ a.toNat) ∧
      (a.toNat + n ≤ env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat)) ∨
    ∃ b ∈ live, b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.addr + b.size

end Rv64mc.ProofF.Shared
