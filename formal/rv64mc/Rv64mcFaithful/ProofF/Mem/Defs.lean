/-
  Rv64mcFaithful.ProofF.Mem.Defs

  **The contracts of the C memory functions of the faithful image** that wave T1 freezes besides `MemcpyGH`
  (`BytecodeNew/Cut.lean`, unchanged): `memset`, `memmove`, `memcmp`. None reaches the allocator, so each is a plain
  `HoldsTH` (`WFcommon.md` section 2) that never stops, writing its stack and its destination's doublewords.

  * **`MemsetGH`**: `memset(dst, c, n)` with `dst` in the heap or the caller's stack (`DstOk`, as `MemcpyGH`'s
    destination); the `n` bytes from `dst` are `c`'s low byte, every other byte outside the callee's stack kept.
    `MemsetH` (`BytecodeNew/Defs.lean`, the pilot's, heap and 8-aligned) follows (`memsetH_of_G`).
  * **`MemmoveGH`**: `memmove(dst, src, n)`, the ranges allowed to overlap: every destination byte is the source's
    byte before the call, every other byte outside the callee's stack kept. The arguments as `MemcpyGH`'s, without
    the ranges' apartness.
  * **`MemcmpH`**: `memcmp(a, b, n)` returns `memcmpVal` (`Spec/Runtime/Mem.lean`'s, the legacy post reused) of the
    two byte strings and writes nothing; both strings readable (`ReadOk`).

  These belong in `ProofF/Shared/Contracts/Mem.lean` once batch I's shared modules land; until then they live here,
  in track T's own area, so that no module of batch I is edited.

  ## Main definitions

  * `MemsetGH`, `MemmoveGH`, `MemcmpH`

  ## Main results

  * `memsetH_of_G`: `MemsetH` from `MemsetGH`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mcFaithful.ProofF.BytecodeNew.Defs
import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.ProofF.Mem

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk InHeap blkW MemsetH)
open Rv64mc.Spec.Runtime (memcmpVal bytesFrom)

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

/-- **`MemsetH` follows from `MemsetGH`** at the same stack: a destination in the heap, 8-aligned, is in the heap
by `DstOk`'s second case, and its doublewords are the pilot's write set; the bytes set are `MemsetGH`'s first
conjunct. -/
theorem memsetH_of_G {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (htop : env.alloc.top % 8 = 0)
    (h : MemsetGH env p i need) : MemsetH env p i need := by
  refine Isa.TContract.mono h ?_ ?_ fun _ _ _ _ _ _ _ hs => hs
  · rintro _ top regs m ⟨⟨he, hs, hst, ⟨hd0, hd1, hd8⟩, hal⟩, hw⟩
    refine ⟨⟨he, hs, hst, ?_, hal⟩, hw⟩
    exact .inr (.inr ⟨by omega, by omega⟩)
  · rintro _ _ regs m r' m' ⟨⟨-, -, -, ⟨-, -, hd8⟩, -⟩, -⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩
    refine ⟨⟨ha, hf.mono fun a hW => ?_, hs, hq.1⟩, hc⟩
    rcases hW with hW | hW
    · exact .inl hW
    · exact .inr ⟨by omega, hW.2⟩

end Rv64mc.ProofF.Mem

/-- info: 'Rv64mc.ProofF.Mem.memsetH_of_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Mem.memsetH_of_G
