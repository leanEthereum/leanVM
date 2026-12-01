/-
  Rv64mcFaithful.ProofF.BytecodeNew.Defs

  What the `counting_sort` region of `Bytecode::new` (`Rv64mc.GenF.Verifier.Bytecode.Bytecode.New`, labels 394 to 497:
  `group_by_word`'s eight passes, `counting_sort::<(u64, u16)>` inlined with the caller's drop of the old copy) needs
  besides the template: the callees' contracts as hypotheses, the blocks the pass reads and writes, and the byte the
  code extracts.

  **The callees** (`memset`, `memcpy`, `halt`) are taken as hypotheses (`MemsetH`, `MemcpyH`, `HaltH`), never
  axioms: the bytes written or copied, a frame (their stack and the destination's bytes), never stopping; `halt` never
  returns and stops with `a0 = 2`. `allocate_first_fit` is `AffSpecT` and `deallocate` `DeallocSpecTC`
  (`ProofF/Alloc`).

  **A pass's blocks**: `starts` (`S`, 2056 bytes) and the copies (`P`, `16 m` bytes), 8-aligned inside the heap
  (`InHeap`). The loops write only `starts` and the new copy, so their frames are `FrameW (blkW a n)`.

  **The key** (`key_eq`): the code shifts the word right by `(j <<< 3) &&& 63` and masks a byte, the Model's
  `byteKey j`.

  ## Main definitions

  * `blkW`, `InHeap`, `MemsetH`, `MemcpyH`, `HaltH`, `keyF`

  ## Main results

  * `shift_eq`, `key_eq`, `getMem_blk`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.CoreH.Tactic
import Rv64mc.Tactic.SymT
import Rv64mc.GenF.Tmpl.Verifier.Bytecode.Bytecode.New
import Rv64mc.Proof.Bytecode.CountingSortPairsW

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW

/-- The bytes `[a, a + n)` as a write set. -/
def blkW (a n : Nat) (x : Word) : Prop := a ≤ x.toNat ∧ x.toNat < a + n

/-- **A block inside the heap**, 8-aligned. -/
def InHeap (env : EnvH) (a n : Nat) : Prop := env.alloc.bottom ≤ a ∧ a + n ≤ env.alloc.top ∧ a % 8 = 0

/-- **`memset(dst, c, n)`**: the `n` bytes from `dst` set to `c`'s low byte, `a0` kept; it writes its stack and
those bytes' doublewords, and never stops. Its arguments: `dst` and the bytes inside the heap. -/
def MemsetH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun regs _ => InHeap env (regs .x10).toNat (regs .x12).toNat)
    (fun regs _ _ m' => ∀ k, k < (regs .x12).toNat →
      m'.getByte (regs .x10 + BitVec.ofNat 64 k) = (regs .x11).truncate 8)
    (fun regs _ a => StackW env (regs .x2) (blkW (regs .x10).toNat (regs .x12).toNat) a)

/-- **`memcpy(dst, src, n)`**: the `n` bytes from `src` copied to `dst`; it writes its stack and the destination's
doublewords, and never stops. Its arguments: both ranges inside the heap and apart. -/
def MemcpyH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => InHeap env (regs .x10).toNat (regs .x12).toNat ∧ InHeap env (regs .x11).toNat (regs .x12).toNat ∧
      ((regs .x10).toNat + (regs .x12).toNat ≤ (regs .x11).toNat ∨
        (regs .x11).toNat + (regs .x12).toNat ≤ (regs .x10).toNat))
    (fun regs m _ m' => ∀ k, k < (regs .x12).toNat →
      m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k))
    (fun regs _ a => StackW env (regs .x2) (blkW (regs .x10).toNat (regs .x12).toNat) a)

/-- **`halt`**: it never returns, and ends the run with `a0 = 2`. -/
def HaltH (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  HoldsTH env p i 0 (fun _ _ => True) (fun _ _ _ _ => False) (fun _ _ _ => False)
    (Stop := fun _ _ r' _ => r' .x10 = 2)

/-- The key of item `i` of `ps` in pass `j`. -/
def keyF (j : Nat) (ps : List (Word × BitVec 16)) : Nat → Nat := fk (Model.byteKey j) ps

/-- The shift the code reads byte `j` at. -/
theorem shift_eq (j : Nat) : ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat = 8 * j % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The byte the code extracts is the Model's key.** -/
theorem key_eq (j : Nat) (w : Word) (h : BitVec 16) :
    ((w >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat) &&& 255#64).toNat = Model.byteKey j (w, h) := by
  rw [Model.byteKey, shift_eq, BitVec.toNat_and, BitVec.toNat_setWidth]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- A word outside a block written by a frame over it is kept. -/
theorem getMem_blk {M M' : MachineState} {a n : Nat} {x : Word} (h : FrameW (blkW a n) M M')
    (hx : x.toNat + 8 ≤ a ∨ a + n ≤ x.toNat) : M'.getMem x = M.getMem x :=
  h x fun ⟨h1, h2⟩ => by omega

/-- A byte as a word. -/
theorem byte_le (x : Word) : (x &&& 255#64).toNat ≤ 255 := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right.trans (by decide)

/-- Word `K + 1` of `starts`, `K` a byte, as a number. -/
theorem start1_toNat {S K : Word} (hS : S.toNat + 2056 < 2 ^ 64) (hK : K.toNat ≤ 255) :
    (S + K <<< 3 + 8#64).toNat = S.toNat + 8 * (K.toNat + 1) := by
  rw [Rv64mc.Proof.Bytecode.CountingSortPairsB.addrK1, toNat_add_ofNat (by omega)]

/-- Word `K` of `starts`, `K` a byte, as a number. -/
theorem start_toNat {S K : Word} (hS : S.toNat + 2056 < 2 ^ 64) (hK : K.toNat ≤ 255) :
    (S + K <<< 3).toNat = S.toNat + 8 * K.toNat := by
  rw [Rv64mc.Proof.Bytecode.CountingSortPairsB.addrK, toNat_add_ofNat (by omega)]

/-- An access of `w` bytes inside a heap block is in a window. -/
theorem win_blk {env : EnvH} {top a : Word} {m : MachineState} (hw : WindowsH env top m) {b n o w : Nat}
    (hb : InHeap env b n) (ha : a.toNat = b + o) (ho : o + w ≤ n) : inWindow a w = true :=
  hw.heap (by unfold InHeap at hb; omega) (by unfold InHeap at hb; omega)

/-- A store of `w` bytes inside a heap block hits no code. -/
theorem noCode_blk {env : EnvH} {top a : Word} {m M : MachineState} (hw : WindowsH env top m)
    (hc : M.code = m.code) {b n o w : Nat} (hb : InHeap env b n) (ha : a.toNat = b + o) (ho : o + w ≤ n)
    (hw0 : 0 < w) : noCodeAt M a w = true :=
  (hw.after hc).noCodeAt (win_blk hw hb ha ho) hw0

/-- A store inside the heap keeps `Static`. -/
theorem static_heap {env : EnvH} {a v : Word} {m : MachineState} (hs : env.Static m)
    (ha : a.toNat < env.alloc.top) : env.Static (m.setMem a v) :=
  EnvH.static_setMem hs (.inl (by have := env.layout; omega))

end Rv64mc.ProofF.BytecodeNew
